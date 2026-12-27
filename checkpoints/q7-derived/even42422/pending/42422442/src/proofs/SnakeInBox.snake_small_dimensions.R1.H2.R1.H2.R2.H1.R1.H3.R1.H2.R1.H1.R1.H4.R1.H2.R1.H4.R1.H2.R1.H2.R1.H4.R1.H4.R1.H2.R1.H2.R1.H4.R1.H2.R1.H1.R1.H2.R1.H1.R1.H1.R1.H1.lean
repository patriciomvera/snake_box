import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 135251742343256) (lf 57349)) (node (lf 1482805) (lf 136351119163408) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 8855401024664405458996) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 6124994647185017716744) (lf 2007157) (lf 2007157))) (node (node (lf 9740205152082650513412) (lf 1335360) (lf 1108015258624950360) (lf 9740205152082650513412)) (node (lf 1548467) (lf 11677466670) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 1117009269511323724) (lf 876647) (lf 876647)) (node (lf 141303956299961) (lf 8560027917512914272268) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1810573) (lf 819754099167117364) (lf 1810573) (lf 1810573)) (node (lf 8412670170696942895236) (lf 138552827412566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 137998775795732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847))) (node (node (lf 59926403964965) (lf 136353670258772) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 1144052852273938472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541573222) (lf 138005219508342) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3260741) (lf 9002947946860493013028) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 3473791) (lf 1098979471933358136) (lf 1204363)) (node (lf 1098979476296319140) (lf 918844280247222288) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761931) (lf 136351656443958) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 882802293115224072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11610988683) (lf 786499) (lf 11610988683) (lf 11610988683)) (node (lf 12685058221) (lf 12080382004) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1135039055815114848) (lf 1990851) (lf 1990851)) (node (lf 2089211) (lf 792723703900438542) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044227608610) (lf 100066497658934) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964745) (lf 900815587817930792) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 1130494776001740822) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 1153022669743390742) (lf 3457297) (lf 3457297))) (node (node (lf 130304007577741) (lf 131948912312387) (lf 130304007577741) (lf 130304007577741)) (node (lf 130856783528078) (lf 900814489917128748) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718439) (lf 138001863344196) (lf 17114718439) (lf 17114718439)) (node (lf 3391829) (lf 1044931881714122790) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 13086752784) (lf 1044942872669372484) (lf 4630814725)) (node (lf 135802102669463) (lf 16643784720) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967398977738) (lf 136353669611584) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975260759) (lf 882780299661443080) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1224988445433233416) (lf 100066497314856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 139650796011694) (lf 13690830912) (lf 139650796011694) (lf 139650796011694)) (node (lf 15638241477) (lf 74772696489992) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 140747018387470) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952352403462) (lf 138551552344128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557309112516) (lf 131948912050216) (lf 127557309112516) (lf 127557309112516)) (node (lf 68726792233005) (lf 137999715713060) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260711) (lf 96768029671460) (lf 3260711) (lf 3260711))) (node (node (lf 97318524510351) (lf 11677319184) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 918829987938271278) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 138002668650576) (lf 132507192107185) (lf 132507192107185)) (node (lf 3490145) (lf 1153049059096592422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 139651063988240) (lf 140751447654470) (lf 2617434119)) (node (lf 1405154423445291048) (lf 17046683688) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8523620447) (lf 954873078608461896) (lf 8523620447) (lf 8523620447)) (node (lf 136905775308983) (lf 140746615881736) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044238822162438) (lf 138551552344104) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 137998105100300) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099733975230) (lf 11811880980) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57728185999397) (lf 112161125564492) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1144026463994478632) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1130533259983028262) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211577) (lf 1153022670682914852) (lf 3211577) (lf 3211577))) (node (node (lf 8781505959783715618958) (lf 112155286634512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 136351521964084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 1130534363923857512) (lf 141303419117745) (lf 141303419117745)) (node (lf 3162479) (lf 140750643134532) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 1099008063262589036) (lf 155655)) (node (lf 64325255864357) (lf 1135006070465789968) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254360342678) (lf 1135006070466150452) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727329169461) (lf 6789140484234552836104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 109960357789828) (lf 13423370312) (lf 9076861061328427384936) (lf 109960357789828)) (node (lf 1564843) (lf 117659421818926) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1080976068271931468) (lf 1892581) (lf 1892581)) (node (lf 136905641238713) (lf 96766419206156) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 954862082686738484) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 16912449632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404873) (lf 138001057775636) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326211) (lf 738672806958759958) (lf 3326211) (lf 3326211))) (node (node (lf 11068532865973856059428) (lf 1144030864524427348) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040730827) (lf 7379508371979579588652) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735787) (lf 138001057890360) (lf 140203907735787) (lf 140203907735787)) (node (lf 3211591) (lf 1071946878650351652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 117660831105059) (lf 1044936275599753272) (lf 1597587)) (node (lf 31339772698647) (lf 1080973869248479248) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 963880277192015936) (lf 778267) (lf 778267)) (node (lf 136905641074869) (lf 1044931879700856840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13758734477) (lf 16107724912) (lf 13758734477) (lf 13758734477)) (node (lf 16980091053) (lf 139650057355316) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 138005084799003) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 7674584203072756809742) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413499013) (lf 109964249595968) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 954862082686615592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 137998776188950) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 9076861016248450646038) (lf 3277077) (lf 3277077))) (node (node (lf 8707709976289488486564) (lf 138551552344160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388905489) (lf 963864884700430380) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017710) (lf 1130537660042870852) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3178841) (lf 7231952430489609371686) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074117765) (lf 116561319460880) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 135801968320663) (lf 11543085096) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1135024762163740736) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 74772696842248) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 109962102112296) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028284) (lf 16107044928) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529086) (lf 96768029392916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 819750800901554310) (lf 954873077803057187) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127557309112456) (lf 954873077803057192) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104396091627) (lf 1130533259848810532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457321) (lf 1062946280089419812) (lf 3457321) (lf 3457321))) (node (node (lf 105015240155279) (lf 13422362640) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309199059) (lf 1135002771931267118) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363537) (lf 1130537660848177232) (lf 141303419363537) (lf 141303419363537)) (node (lf 3195235) (lf 936849889374634040) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134560903) (lf 11544059948) (lf 1108015258624950342) (lf 10134560903)) (node (lf 16711622837) (lf 11543248940) (lf 16711622837) (lf 16711622837)) (node (lf 2089183) (lf 8855401035659521736776) (lf 2089183) (lf 2089183)) (node (lf 140204310323383) (lf 1153051256106614792) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429642899) (lf 918841537910636588) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 16644669516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130533258238197772) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002353) (lf 101159767834644) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10920940896786378440740) (lf 1080976073842098252) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100344237589254090412032012) (lf 1135023662652096552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 140754334040102) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473723) (lf 1153029267752779812) (lf 3473723) (lf 3473723))) (node (node (lf 131953275027628) (lf 131948911853584) (lf 131953275027628) (lf 131953275027628)) (node (lf 120960574963908) (lf 7896107282434980642868) (lf 120960574963908) (lf 120960574963908)) (node (lf 9445818464107209818288) (lf 1130534364192292972) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3285391) (lf 134152230699078) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 140753864360052) (lf 1138821)) (node (lf 101716973740197) (lf 100062001020944) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 954863182198341686) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101521842143284) (lf 1153011673687425032) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11476770955) (lf 14228414548) (lf 1153055660864077932) (lf 11476770955)) (node (lf 2056363) (lf 138550143057966) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1117024662674341964) (lf 1876131) (lf 1876131)) (node (lf 1153058410315284664) (lf 140746884169740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1400995) (lf 98962489499700) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 139654083887216) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 16845045780) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 8707601875600417259542) (lf 3547567) (lf 3547567))) (node (node (lf 97318390292645) (lf 117660831187030) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 819749694476828716) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 1130533261190987832) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 1153049058962374692) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 1597456) (lf 1153049060304551992) (lf 1409359877)) (node (lf 65425170161703) (lf 1080976068271767568) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810635) (lf 1135017065582231616) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 7231952413996934955016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9961448974183116652550) (lf 16912769148) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362592303) (lf 116560447045686) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 1130485978969063432) (lf 7852630117) (lf 7852630117)) (node (lf 114852565098911132447113276) (lf 828759097989333006) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682631049378) (lf 117660831105088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333810761) (lf 900819985864507432) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 1130534358420930582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326231) (lf 747687702794911780) (lf 3326231) (lf 3326231))) (node (node (lf 8707709976289488437388) (lf 136355549569136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1135001672419639340) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 138002668585030) (lf 62129856913489) (lf 62129856913489)) (node (lf 3342681) (lf 1153022670817132582) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1105927) (lf 13087014928) (lf 1062957271447437380) (lf 1105927)) (node (lf 9076626847213796245654) (lf 13422362664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1135039055815114816) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672243) (lf 936823495189987336) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243022085866012676) (lf 112163272884264) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 140754333794312) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358953183) (lf 936838887815544852) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8486322024707295297670) (lf 109964249792584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 136352864206888) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 140754334023716) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522861) (lf 7231952429390097743908) (lf 3522861) (lf 3522861))) (node (node (lf 131403384971431) (lf 786448) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 7896026217641687826484) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 138004547862616) (lf 132507057856721) (lf 132507057856721)) (node (lf 3178857) (lf 1071957878195994680) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 11677491246) (lf 1098992666073038928) (lf 11208417415)) (node (lf 499739) (lf 117659287601196) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 136352864403528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968232630) (lf 738667307118788620) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145159) (lf 136350985904172) (lf 118209782145159) (lf 118209782145159)) (node (lf 112713432342661) (lf 14227865684) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 140754333827084) (lf 16040911015) (lf 16040911015)) (node (lf 1157564759124410608) (lf 936856480001851412) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 7181033515) (lf 1144026466477916236) (lf 7181033515) (lf 7181033515)) (node (lf 114912724082885) (lf 131948912312360) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 138001864065092) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440961) (lf 1062939679261245476) (lf 3440961) (lf 3440961))) (node (node (lf 1466419) (lf 1080958476085461008) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395)) (node (lf 3457393) (lf 1062963873080770640) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 882806687940509752) (lf 1138823)) (node (lf 134702591025317) (lf 6442975248) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854937160) (lf 900819987475267638) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104664576213) (lf 747672310840082440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 909820592747806859) (lf 14362001475) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8389140541) (lf 109963242962996) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 9298239993616737894484) (lf 1892515) (lf 1892515)) (node (lf 2056315) (lf 96766552866830) (lf 2056315) (lf 2056315))) (node (node (lf 24741763391493) (lf 1144013272338382900) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933703852103) (lf 94562295316520) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110461640) (lf 138005084798996) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326217) (lf 936845489583292438) (lf 3326217) (lf 3326217))) (node (node (lf 103915728511141) (lf 1144031964036055126) (lf 103915728511141) (lf 103915728511141)) (node (lf 122059750981774) (lf 136350985093164) (lf 122059750981774) (lf 122059750981774)) (node (lf 16175194287) (lf 140754334187576) (lf 16175194287) (lf 16175194287)) (node (lf 3490125) (lf 882802295128490022) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 94562496643088) (lf 1153052358839484472) (lf 2483134469)) (node (lf 101717107957927) (lf 116554675683344) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 136353132675136) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 9002839845076273135624) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9346855575561) (lf 17046683715) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 16644489270) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1130504670667014152) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131228) (lf 1044931880103510030) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 131954482479168) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 136351656099880) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930661) (lf 1130494776941264932) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309861) (lf 8707610890496253411364) (lf 3309861) (lf 3309861))) (node (node (lf 11142112669538808283150) (lf 1144052854756982908) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716465226405969936) (lf 918829986595995694) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662171728) (lf 138004682096710) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3318163) (lf 936839987864404006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 138549404860432) (lf 1153051260133146692) (lf 4764803079)) (node (lf 35737953558581) (lf 786472) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810637) (lf 918844281589432392) (lf 1810637) (lf 1810637)) (node (lf 140204444672215) (lf 1044909887320686600) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237015) (lf 10939531304) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 131954818023496) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1130494775330652172) (lf 7047274567) (lf 7047274567)) (node (lf 140204310388927) (lf 140748494503956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833174537) (lf 954875276826345539) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 112156629106728) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 137999849930790) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522869) (lf 8560118002699601379364) (lf 3522869) (lf 3522869))) (node (node (lf 7010555477762724118670) (lf 17046683664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610181) (lf 900818886352961588) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057660081) (lf 17180590107) (lf 132507057660081) (lf 132507057660081)) (node (lf 3178861) (lf 936856486444400708) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541129293829) (lf 13087703092) (lf 9076861048134287851600) (lf 22541129293829)) (node (lf 1007679) (lf 138550008840236) (lf 1007679) (lf 1007679)) (node (lf 1585320401323098192) (lf 1135043458961997896) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956300021) (lf 6789140486433576091660) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12416376969) (lf 95668451147822) (lf 12416376969) (lf 12416376969)) (node (lf 117111747289221) (lf 139652204838996) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 1130511268139532302) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304157634800) (lf 129749620555796) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 11745452171) (lf 963886881576763476) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 136355548889128) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 138004279984232) (lf 69826572574823) (lf 69826572574823)) (node (lf 3547567) (lf 936838888352776228) (lf 3547567) (lf 3547567))) (node (node (lf 16308936883) (lf 900815587817930768) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 8855392017465150701620) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 140754334679156) (lf 16577880275) (lf 16577880275)) (node (lf 3228021) (lf 127555160834136) (lf 3228021) (lf 3228021)))))) (node (node (node (node (node (lf 90117) (lf 3277175) (lf 17181311064) (lf 90117)) (node (lf 64324987412517) (lf 1135002771930857488) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254830145746) (lf 9298122882434240004148) (lf 135254830145746) (lf 135254830145746)) (node (lf 68727329415253) (lf 675614715594063880) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9740205152083120300038) (lf 548928) (lf 140753326932056) (lf 9740205152083120300038)) (node (lf 1548459) (lf 109962840309806) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 9298113888429124780108) (lf 942183) (lf 942183)) (node (lf 136905775456441) (lf 828759097855115276) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1810621) (lf 98966985769012) (lf 1810621) (lf 1810621)) (node (lf 8412670172895966150788) (lf 139652339056726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960348811304) (lf 137999715434516) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260675) (lf 792723704437309462) (lf 3260675) (lf 3260675))) (node (node (lf 59926403964941) (lf 136353669611587) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 783720897457799212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 17181311003) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3293509) (lf 9076734923155465437220) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 3506559) (lf 140749836959800) (lf 1335435)) (node (lf 1098981675319574692) (lf 954873077803057168) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761883) (lf 1135007169977778230) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 96766150623240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13758472331) (lf 1597536) (lf 13758472331) (lf 13758472331)) (node (lf 1548469) (lf 131953475846196) (lf 1548469) (lf 1548469)) (node (lf 1990819) (lf 1144046255204073568) (lf 1990819) (lf 1990819)) (node (lf 2056435) (lf 6789140487533087719438) (lf 2056435) (lf 2056435))) (node (node (lf 88255274378863047984037892) (lf 107214598307894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 95663954444328) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 138000521674774) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 1153029266813255702) (lf 3522833) (lf 3522833))) (node (node (lf 103915460010125) (lf 131954482479200) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 7822338316140471222316) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1130531062973005892) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424597) (lf 1062946280223637542) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 109962102112272) (lf 140750642266180) (lf 9463472261)) (node (lf 135801968418983) (lf 138546787385360) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1135023662652096576) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 8560172030501967134728) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225023080250851340) (lf 100060054863912) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1441187619047702584) (lf 14227767360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 74775045799944) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 100617059360903) (lf 139648916504640) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362699776136) (lf 16643522600) (lf 114362699776136) (lf 114362699776136)) (node (lf 110016824881924623630630988) (lf 936838890701586468) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309863) (lf 936845490522816548) (lf 3309863) (lf 3309863))) (node (node (lf 105015240155303) (lf 12080021520) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422757064) (lf 954858784957300782) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363561) (lf 1130531063778312272) (lf 141303419363561) (lf 141303419363561)) (node (lf 3514795) (lf 9076861025044543668262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 1335336) (lf 127550328864838) (lf 4764917767)) (node (lf 12416639157) (lf 95669054717996) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 8855392028460266979400) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421719) (lf 9003056017858387312648) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1252047979033059334) (lf 139651063988264) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 97926681115943860034904130) (lf 117661435084876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 1130517865075179532) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099197104318) (lf 127555160834068) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112224777) (lf 112156629106755) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 963886874261880872) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1130534359494672422) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277113) (lf 882795691616272420) (lf 3277113) (lf 3277113))) (node (node (lf 8781505959233624260750) (lf 116553870016528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1135006070465888308) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014928) (lf 1130537662458789992) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3211631) (lf 114361021104198) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 1108015262517346412) (lf 548871)) (node (lf 64325255864341) (lf 100059853537296) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254830145686) (lf 9298239976024551850036) (lf 135254830145686) (lf 135254830145686)) (node (lf 13724936101522781798484) (lf 7674584199774221926408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1138699) (lf 13691543628) (lf 1153055660595642472) (lf 1138699)) (node (lf 2056383) (lf 11677728814) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 136353132838988) (lf 1925349) (lf 1925349)) (node (lf 141303956185273) (lf 140749300662284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 319523) (lf 963877534721294388) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 17046683744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 138001863180308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935))) (node (node (lf 11068532857727317475340) (lf 1144030862041055299) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027415695) (lf 7527082324569524437036) (lf 14027415695) (lf 14027415695)) (node (lf 16175194347) (lf 1130517868027969592) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 1098968476817227812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 131952334995523) (lf 1098979471933505592) (lf 7158066364012550996100)) (node (lf 65424767508519) (lf 136352864206864) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 109957605818432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 1062946278210371592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828891447050372) (lf 2031779) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2072765) (lf 12214337590) (lf 2072765) (lf 2072765)) (node (lf 7852597349) (lf 1130480481410842632) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 738668410120208398) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229502117) (lf 112161125400640) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 963869282075574312) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 137998776336406) (lf 15906726091) (lf 15906726091)) (node (lf 3162391) (lf 792724804888477732) (lf 3162391) (lf 3162391))) (node (node (lf 8707655931444491223180) (lf 139648916504672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 9371909854331165917228) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385)) (node (lf 3211609) (lf 828753596807315494) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221601413) (lf 117658683621392) (lf 9002947964452679057476) (lf 13221601413)) (node (lf 7010591510958326464662) (lf 11677319208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 131948912312384) (lf 6241820749) (lf 6241820749)) (node (lf 13798732086116386258998) (lf 1044909887320539144) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14161207443) (lf 109955995164712) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028280) (lf 2031680) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 1130534357481406472) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902398014) (lf 828752495148040212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1035927981531652258) (lf 954873085252239432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249731208) (lf 963880277192015912) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873101) (lf 1130534359360454692) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391789) (lf 1098975077108449316) (lf 3391789) (lf 3391789))) (node (node (lf 131404458762415) (lf 13690830864) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 1144009971320225838) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 1130538760359821392) (lf 141303419363505) (lf 141303419363505)) (node (lf 3228003) (lf 101166881636408) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208302727) (lf 11543273516) (lf 140753326932038) (lf 11208302727)) (node (lf 136351858475188) (lf 109962706092076) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332690018385) (lf 1117010368754532424) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310192311) (lf 1153055654153191432) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282159239) (lf 954870334929666092) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 138552156323916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1130534357749841932) (lf 16577798375) (lf 16577798375)) (node (lf 141304358969585) (lf 101160975794196) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1400875) (lf 136353133387852) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 1144030862041055272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 101166881374235) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3350935) (lf 936838887815823396) (lf 3350935) (lf 3350935))) (node (node (lf 131953275027628) (lf 16643325968) (lf 131953275027628) (lf 131953275027628)) (node (lf 134155184283858) (lf 900818887963639860) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445818464106941382832) (lf 1130537662727225452) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3309935) (lf 17181311046) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 140753998577782) (lf 1204357)) (node (lf 134702591025331) (lf 109955995140112) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 100062001102902) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028083) (lf 792724803009429512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624254603) (lf 14227767363) (lf 1153056760375722092) (lf 13624254603)) (node (lf 1126004373065187498) (lf 139649654702126) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925351) (lf 1117010369559838804) (lf 1925351) (lf 1925351)) (node (lf 1121531563521933496) (lf 9003074034455920082956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1466531) (lf 107214464090164) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 16913465468) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803273) (lf 138004279394324) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178761) (lf 9002749780780306956310) (lf 3178761) (lf 3178761))) (node (node (lf 97318390292621) (lf 1080981571400237142) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040681615) (lf 819749696624312364) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 1130534360702631992) (lf 132507192058031) (lf 132507192058031)) (node (lf 3293515) (lf 9076861023945032040484) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 10939072528) (lf 9076861034940148318264) (lf 2483101701)) (node (lf 65424633159703) (lf 136353132675088) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1144024264971190336) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 828737102924939272) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222795) (lf 16912449603) (lf 11745222795) (lf 11745222795)) (node (lf 8523358271) (lf 117659958689846) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1130493675550572552) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719085) (lf 882802293517877262) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1026915284114751620) (lf 10939531328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 963870381587218472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1130537656955863062) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 7674593222366639472676) (lf 3178789) (lf 3178789))) (node (node (lf 1433647) (lf 1144046255204073539) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1144008871808598060) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 16845045830) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359067) (lf 1153029267886997542) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 16644333584) (lf 140750642413636) (lf 1006706695)) (node (lf 9076653869361651826838) (lf 13690830888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 138555109113920) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538391) (lf 8560226073697495678984) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039680132456466) (lf 116561319460904) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1130481581190922252) (lf 1892455) (lf 1892455)) (node (lf 141304358953151) (lf 90165859352596) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 31338833174565) (lf 1135017070347386952) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 1135017065582231592) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 138000521805862) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359023) (lf 828752496087728164) (lf 3359023) (lf 3359023))) (node (node (lf 131403384971407) (lf 16107044880) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 819754094670823476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856689) (lf 138004682096728) (lf 132507057856689) (lf 132507057856689)) (node (lf 3211625) (lf 1098979475960266808) (lf 3211625) (lf 3211625)))) (node (node (node (lf 747680011046158471) (lf 13087653934) (lf 140751447720016) (lf 747680011046158471)) (node (lf 1007677) (lf 11543511084) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348696) (lf 1135017065582428232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 6051207673089068548108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963870385950048390) (lf 136350985117740) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377215173) (lf 131955623329876) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 1130485979371716622) (lf 16577781927) (lf 16577781927)) (node (lf 141304291885304) (lf 17180442644) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11745468587) (lf 1144026463994478659) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 16643784744) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007367613317292) (lf 16845766726) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473729) (lf 1098968476817080356) (lf 3473729) (lf 3473729))) (node (node (lf 3691421747) (lf 1135001672419213328) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 9371846808334429126708) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 1098992670099800144) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 8560172056890246201400) (lf 1204359)) (node (lf 846777897163571364) (lf 131948912050192) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549291054346977352) (lf 918834385984782390) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664576181) (lf 8560036922513145774088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1144050659022061652) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 6051207674188580175886) (lf 1024123) (lf 1024123))) (node (node (lf 55528357437477) (lf 100066497396790) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874311) (lf 900814488306286632) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 138005219033108) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326221) (lf 96767090294806) (lf 3326221) (lf 3326221))) (node (node (lf 97318390243469) (lf 1144031961552699459) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855844003982) (lf 1135001672419377196) (lf 130855844003982) (lf 130855844003982)) (node (lf 17114718443) (lf 107756837699611) (lf 17114718443) (lf 17114718443)) (node (lf 3539277) (lf 96768163889190) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630618117) (lf 95668450738192) (lf 1153055657374416952) (lf 4630618117)) (node (lf 105015777091751) (lf 136353669611536) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 1135019264605519936) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 1153022668803866632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361898509) (lf 17047249022) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819292335) (lf 138550679928886) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1130511267736879112) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131196) (lf 140749300678670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 16644333632) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 109955995140136) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 138000521789476) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326245) (lf 1153012775078117412) (lf 3326245) (lf 3326245))) (node (node (lf 11142328850567594852390) (lf 1144052856904466556) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027432137) (lf 136351119310894) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792527921232) (lf 138005084799046) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3375457) (lf 1153035864956862502) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543626759) (lf 138551552344080) (lf 1153052359644790852) (lf 1543626759)) (node (lf 31339772813353) (lf 16107044904) (lf 31339772813353) (lf 31339772813353)) (node (lf 2072797) (lf 8855355999663247949896) (lf 2072797) (lf 2072797)) (node (lf 140204444672183) (lf 1062924286098604040) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832446984199) (lf 13087014952) (lf 47832446984199) (lf 47832446984199)) (node (lf 1663171) (lf 16644636744) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 138000521592844) (lf 7047274535) (lf 7047274535)) (node (lf 140203773386943) (lf 96768163627028) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 57728185999399) (lf 954875284275494988) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 1080976068271767592) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 1130517866820010022) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359031) (lf 8707691955289546227748) (lf 3359031) (lf 3359031))) (node (node (lf 8781505959783715651750) (lf 100059182333968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 954862082686713908) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314385) (lf 17180876888) (lf 141303419314385) (lf 141303419314385)) (node (lf 3195245) (lf 107763951403076) (lf 3195245) (lf 3195245)))) (node (node (node (lf 40134926016521) (lf 12215148598) (lf 1153055658985029712) (lf 40134926016521)) (node (lf 417835) (lf 139649520484396) (lf 417835) (lf 417835)) (node (lf 843877) (lf 1144050658216755272) (lf 843877) (lf 843877)) (node (lf 136905775554793) (lf 738667309400621068) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1515657) (lf 107214061436974) (lf 1515657) (lf 1515657)) (node (lf 8412670172896167502018) (lf 14362083414) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 137998239318030) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162371) (lf 17180590100) (lf 3162371) (lf 3162371))) (node (node (lf 15772016811) (lf 116554675683395) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1135039055815114792) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 138004548419692) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178821) (lf 8560226089090658467876) (lf 3178821) (lf 3178821))) (node (node (lf 12282388627) (lf 954858784151683088) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1117009267900710964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 140754334695542) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 129754184122456) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3309943) (lf 1099005864239333480) (lf 155653)) (node (lf 64324987412501) (lf 98962489376784) (lf 64324987412501) (lf 64324987412501)) (node (lf 122060220809366) (lf 1080962874132398132) (lf 122060220809366) (lf 122060220809366)) (node (lf 68727329415221) (lf 6125057697579801018376) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13490004103) (lf 1597504) (lf 140753461166168) (lf 13490004103)) (node (lf 2056381) (lf 112161863598126) (lf 2056381) (lf 2056381)) (node (lf 942187) (lf 9371900864724097204300) (lf 942187) (lf 942187)) (node (lf 141303956283625) (lf 882802293383659532) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14765490316) (lf 107214463828020) (lf 14765490316) (lf 14765490316)) (node (lf 12027736550504451858498) (lf 16107044960) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960214593576) (lf 137999849668628) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3285391) (lf 6789140491931134230550) (lf 3285391) (lf 3285391))) (node (node (lf 59926403915789) (lf 136353670520916) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 7379481350381815316524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541573166) (lf 17181925552) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3342661) (lf 1153035864822644772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3539327) (lf 8560226100085774745656) (lf 1597579)) (node (lf 1098981675520925860) (lf 963880277192015888) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 778315) (lf 1144014369366736950) (lf 778315) (lf 778315)) (node (lf 136905641205973) (lf 936845488643768328) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11610988677) (lf 16107462768) (lf 11610988677) (lf 11610988677)) (node (lf 16980091061) (lf 16644472884) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 138555109113952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414891845003001860) (lf 136351656992822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852101) (lf 819754091852234792) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742795) (lf 1130504671606538262) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 140747555258390) (lf 3178773) (lf 3178773))) (node (node (lf 130303739076749) (lf 16644333664) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 918828888426643500) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 1130533261996294212) (lf 16040911023) (lf 16040911023)) (node (lf 3473749) (lf 1098975077242667046) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 112163272884240) (lf 936856480538820676) (lf 11074084997)) (node (lf 105015642742935) (lf 136355548889104) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1080981565829988416) (lf 6510321749) (lf 6510321749)) (node (lf 65428660084791) (lf 1153029265873731592) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1225023080250851336) (lf 10939269160) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1441187619047702584) (lf 14362001472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 137997836812296) (lf 16443613413) (lf 16443613413)) (node (lf 69826975227999) (lf 738672804676943892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 127005875364007) (lf 139651063988288) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 138546787123240) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110016382146554406048989228) (lf 137999715860516) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 96768029818916) (lf 3326247) (lf 3326247))) (node (node (lf 97318524477583) (lf 12214255632) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1080959575597514798) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1130533262801600592) (lf 132507192074449) (lf 132507192074449)) (node (lf 3539297) (lf 882806693846089784) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 1597480) (lf 17180590150) (lf 4765048839)) (node (lf 136901614297269) (lf 98967589650476) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 1117009269242888264) (lf 1827031) (lf 1827031)) (node (lf 140204310421687) (lf 1153049057083326472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044238822162438) (lf 94568939257900) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926090784102505085681668) (lf 13690994764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 137998105247756) (lf 7986798631) (lf 7986798631)) (node (lf 9408965512754617893054) (lf 134152230699028) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57728185999369) (lf 112163273048140) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 116554675683368) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1130537658029604902) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359035) (lf 7674728330355460833316) (lf 3359035) (lf 3359035))) (node (node (lf 132503030849709) (lf 117653515862032) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206597) (lf 7527172400960118521908) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107210014896) (lf 1130538761970434152) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3244399) (lf 11811881030) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 140753327489132) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 918834384642424848) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 900819985864589366) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936101522781667380) (lf 738665111585325064) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1006739467) (lf 13690830915) (lf 9076870070726705397868) (lf 1006739467)) (node (lf 1466539) (lf 131953073193006) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 1135019264605683788) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284712) (lf 1153022669072302092) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1351843) (lf 98962489376803) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 16644964464) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 16844898324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3416479) (lf 738672808166719510) (lf 3416479) (lf 3416479))) (node (node (lf 11068532865973856059404) (lf 1144030866671910996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040845521) (lf 810742497369554988) (lf 16040845521) (lf 16040845521)) (node (lf 132507192090799) (lf 138001058037816) (lf 132507192090799) (lf 132507192090799)) (node (lf 3260743) (lf 1107975676206186532) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 1335312) (lf 140749837107256) (lf 1089541)) (node (lf 65424767508503) (lf 954875276826345488) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1080973869248479296) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 1098975075229401096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 2031683) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1130481580922486792) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 8560027918612425900046) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692565637) (lf 112163272884288) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 98962489376808) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 1130531059885998102) (lf 16040943819) (lf 16040943819)) (node (lf 3211543) (lf 6789149506826970382372) (lf 3211543) (lf 3211543))) (node (node (lf 8707709976289488486540) (lf 139646433230915) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395921) (lf 1080958476085887020) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 140754334285892) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277145) (lf 8560118003799113007142) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 117660831105040) (lf 1153035866970128452) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 12214255656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 16643784768) (lf 8389369941) (lf 8389369941)) (node (lf 13798700558169410289718) (lf 1062924286098456584) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161436819) (lf 109964249595944) (lf 14161436819) (lf 14161436819)) (node (lf 175926223011896) (lf 16912449600) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547813) (lf 1130537656016338952) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544365527102) (lf 882795691481792532) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1035923583015338118) (lf 963880282359513160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328511995280900106) (lf 109957605818408) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 1130537657895387172) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457325) (lf 1107982276363206692) (lf 3457325) (lf 3457325))) (node (node (lf 131403519221903) (lf 14227767312) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 7379517383576880857140) (lf 16309215443) (lf 16309215443)) (node (lf 132507191877809) (lf 140754334384208) (lf 132507191877809) (lf 132507191877809)) (node (lf 3309923) (lf 1044936280431722552) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10134610055) (lf 13087637548) (lf 140753863868486) (lf 10134610055)) (node (lf 516157) (lf 112161729380396) (lf 516157) (lf 516157)) (node (lf 53332555800657) (lf 9298122893429356281928) (lf 53332555800657) (lf 53332555800657)) (node (lf 9372063017957968363734) (lf 6051171644292049518604) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429642887) (lf 94568939520044) (lf 14429642887) (lf 14429642887)) (node (lf 117111747322053) (lf 139651667968076) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1130537656284774412) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751857) (lf 1098979471933243412) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 3154485291) (lf 136353133649996) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1080981565829988392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 101166881923128) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375425) (lf 90165859631140) (lf 3375425) (lf 3375425))) (node (node (lf 16107577518) (lf 918828887084204048) (lf 16107577518) (lf 16107577518)) (node (lf 1098999269653364932) (lf 8855337974269622157364) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818463007429755056) (lf 1130538762238869612) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3375473) (lf 114361021169744) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 882806686732550200) (lf 1335429)) (node (lf 134702322573477) (lf 116553870213136) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 1080963973643763766) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641320661) (lf 6789149491433807593480) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476787339) (lf 14228676692) (lf 11476787339) (lf 11476787339)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1080980466318442580) (lf 1990887) (lf 1990887)) (node (lf 1153058410315186360) (lf 9076861010750892507148) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1351717) (lf 1080962877555081268) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 17047683198) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 138004547862548) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211529) (lf 1153011674626949142) (lf 3211529) (lf 3211529))) (node (node (lf 95119232770189) (lf 136353804476502) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 1116992774689177644) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 1130537659237564472) (lf 17114734831) (lf 17114734831)) (node (lf 3391821) (lf 1153055656032239652) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 13086556176) (lf 1153051259327840312) (lf 4630585349)) (node (lf 93696104730989123407855654) (lf 1135019264605519888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 954875276826345536) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 828737104132898824) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222791) (lf 16913031292) (lf 11745222791) (lf 11745222791)) (node (lf 4228309039) (lf 12214599734) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1130494775062216712) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719069) (lf 936845489046421518) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1026919682161262724) (lf 13087014976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 100062001020968) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 1130538756467507222) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 747687704002871332) (lf 3195173) (lf 3195173))) (node (node (lf 61026049810471) (lf 138555109433468) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 819750793988456494) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 138004279394374) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391835) (lf 936839987327451174) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 16643547152) (lf 1153049061109858372) (lf 1543577607)) (node (lf 9076653868811560468630) (lf 14227767336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810645) (lf 7822338331533634011208) (lf 1810645) (lf 1810645)) (node (lf 136905775538359) (lf 9002947931467330224136) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10182981059645083369476) (lf 117653515862051) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 614467) (lf 117661166649416) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 137998104690700) (lf 7449944167) (lf 7449944167)) (node (lf 141304358887615) (lf 1044925280483049492) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 22542605918217) (lf 1144024264971190339) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 1144024264971190312) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 1130504672680280102) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 7674674287159932289060) (lf 3457327) (lf 3457327))) (node (node (lf 105015105872015) (lf 2031632) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 8855256909476329340980) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 138005084799064) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309929) (lf 1107986675215024184) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 12080930868) (lf 9003056057440805912656) (lf 1122313)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 1144024264971386952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957162926262) (lf 6125057699778824273932) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1237129) (lf 107214061174830) (lf 1237129) (lf 1237129)) (node (lf 125907571875973) (lf 16644735060) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996326) (lf 1130494775464869902) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 141304291885296) (lf 1098992666072973332) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11611234443) (lf 1144026468625399884) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 138546787385384) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 138002669371472) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 1107975676206039076) (lf 3506497) (lf 3506497))) (node (node (lf 12282405043) (lf 819750793317302288) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 918833286473154612) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 140754334629998) (lf 16443662547) (lf 16443662547)) (node (lf 3178869) (lf 1107999869354557520) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1153029269094957112) (lf 1335431)) (node (lf 9002857885867424759972) (lf 16643522576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054346960968) (lf 954863183003811894) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 134706483601589) (lf 1153012773199069192) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 42334217707533) (lf 786467) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107765) (lf 116560312827956) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1144050659156279382) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 792716007318929422) (lf 1040507) (lf 1040507))) (node (node (lf 29139809902597) (lf 107214598045750) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453641) (lf 94564442800168) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465800) (lf 17181925396) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162383) (lf 1098975076168925206) (lf 3162383) (lf 3162383))) (node (node (lf 130304007577765) (lf 1144031966183538774) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159822) (lf 7527172396562072010796) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773485231) (lf 138001863196740) (lf 140203773485231) (lf 140203773485231)) (node (lf 3178833) (lf 936845490657034278) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 98966985670672) (lf 936856480001867844) (lf 2483200005)) (node (lf 101717107859607) (lf 136353803845648) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 116554675683392) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 882780298453483528) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 44531361898505) (lf 98966985670696) (lf 44531361898505) (lf 44531361898505)) (node (lf 17114325175) (lf 139650191573046) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 137997836664840) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345000124) (lf 1153022669206519822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811084653856798556166) (lf 16644595776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 116553870213160) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1130504672546062372) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 828759099465728036) (lf 3162407) (lf 3162407))) (node (node (lf 11142328850567594852366) (lf 327696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948557) (lf 7527172397661583638574) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 138005219033158) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408225) (lf 1044926379995103270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 139648916504592) (lf 1153055658179723332) (lf 2617368583)) (node (lf 35737953558569) (lf 2031656) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 1117004871196311624) (lf 1826911) (lf 1826911)) (node (lf 136905775440087) (lf 1098953083654438920) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1252030384766599174) (lf 131954482479144) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130504670935449612) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106334) (lf 101166881374228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241161) (lf 963882476215304227) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 136353132675112) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 137999850078246) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424567) (lf 9002839860469435924516) (lf 3424567) (lf 3424567))) (node (node (lf 8781442908838841073806) (lf 4295294992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327403610133) (lf 98962489475124) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419314353) (lf 17181925464) (lf 141303419314353) (lf 141303419314353)) (node (lf 3244397) (lf 1044942877501489220) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740205138888510980100) (lf 12214362166) (lf 1153056758496673872) (lf 9740205138888510980100)) (node (lf 94905178124558540946620442) (lf 98967723868206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 9372081006510169096264) (lf 942181) (lf 942181)) (node (lf 136905775554745) (lf 7674584201973245181964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12349259912) (lf 1144009973803499566) (lf 12349259912) (lf 12349259912)) (node (lf 7822338331541218279556) (lf 131955757547606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040680) (lf 1130533258372415502) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3187075) (lf 1108015258624950292) (lf 3187075) (lf 3187075))) (node (node (lf 8633859947400709554314) (lf 116561319559252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 138555109113896) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 138004682637422) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195205) (lf 8707800041680603316260) (lf 3195205) (lf 3195205))) (node (node (lf 16308953267) (lf 963865983540641808) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 9298113875234985246772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 792710509358055432) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 130853695766616) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 140753059053672) (lf 90119)) (node (lf 31339638464533) (lf 136351521865744) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 136351522226228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329300533) (lf 792723703497785352) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13490004101) (lf 13422362691) (lf 140753863868504) (lf 13490004101)) (node (lf 1564851) (lf 116559910174766) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 9371909871923351961676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283577) (lf 936845488912203788) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1335331) (lf 900818892459933748) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 2031712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803303) (lf 16845766676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 7231862349700968775702) (lf 3318163) (lf 3318163))) (node (node (lf 11068316684945203691532) (lf 1135023667417153620) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 783720899605282860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584177088541540398) (lf 1130511270958104632) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3162439) (lf 1044925280483475492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 10939293712) (lf 1153035866164822072) (lf 1335443)) (node (lf 1499191) (lf 109957605818384) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 954873077803057216) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 96766150770696) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13758472325) (lf 16107044931) (lf 13758472325) (lf 13758472325)) (node (lf 1548461) (lf 138550545711156) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 138004682096667) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 738668408912248846) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 1144021519950659638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 900818886352863272) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 1130511268676403222) (lf 7449960523) (lf 7449960523)) (node (lf 3195157) (lf 1153035863883120662) (lf 3195157) (lf 3195157))) (node (node (lf 6936768500368374268044) (lf 16644595808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 954857685445673004) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 1130534361507938372) (lf 17114718383) (lf 17114718383)) (node (lf 3359063) (lf 140749300875302) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 116553870237712) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 135802505322663) (lf 1135039055815114768) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 136353803845696) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162423) (lf 936823494653034504) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1225023080250834952) (lf 13086752808) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1441187619047702584) (lf 786496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933)) (node (lf 69826975227967) (lf 747687700647411732) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 127005338427527) (lf 918844288233209928) (lf 127005338427527) (lf 127005338427527)) (node (lf 127556839309448) (lf 918844280247222312) (lf 127556839309448) (lf 127556839309448)) (node (lf 110016824868412175078228012) (lf 1130531060825522212) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424553) (lf 1044931881579905060) (lf 3424553) (lf 3424553))) (node (node (lf 131403519221927) (lf 524304) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 136351119573038) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 1130534362313244752) (lf 132507192074417) (lf 132507192074417)) (node (lf 3162467) (lf 101166881488952) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 11543085091) (lf 140753058463814) (lf 9597689991)) (node (lf 16711622839) (lf 100067101294636) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 9298113886230101524552) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 9076861008551869251592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282159251) (lf 107213926957100) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1130531059214909452) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002361) (lf 17181310996) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10920724715757726105608) (lf 1080976071694614604) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100344827939109294114947140) (lf 1080980466318344232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1130538757541249062) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391803) (lf 882795692824231972) (lf 3391803) (lf 3391803))) (node (node (lf 11879694508) (lf 6442778640) (lf 11879694508) (lf 11879694508)) (node (lf 1098999269653364932) (lf 7822320306140008218676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8892402629997261095088) (lf 140754334580840) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3260783) (lf 129754184122438) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 140753461706862) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 963870381587218448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 918834384642506806) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9597722763) (lf 13691805772) (lf 9076897092324469669996) (lf 9597722763)) (node (lf 2056371) (lf 16644423726) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1144026463994642508) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360888) (lf 1153029266142167052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1368227) (lf 98966986031156) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 138002668584980) (lf 132506789388489) (lf 132506789388489)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 11068532865973856010252) (lf 117654187327555) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966988943) (lf 9297969755648862617644) (lf 14966988943) (lf 14966988943)) (node (lf 140203907735783) (lf 1130531062167699512) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293511) (lf 140748494929956) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 548880) (lf 9003056044246666379320) (lf 872488965)) (node (lf 65424633258023) (lf 112156629106704) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 136352864206912) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 140749300629512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1215980696489771014) (lf 2031811) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 4362592311) (lf 112162400469046) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 137997836255240) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 792724803412082702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502000967812) (lf 116561319460928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 1080962874132037672) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1130533258909286422) (lf 16040943787) (lf 16040943787)) (node (lf 3277079) (lf 7231871364596804927524) (lf 3277079) (lf 3277079))) (node (node (lf 8707709974640019669132) (lf 139651063988320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418129) (lf 136350985355308) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 114354578571291) (lf 62129856946257) (lf 62129856946257)) (node (lf 3293529) (lf 9002839861568947552294) (lf 3293529) (lf 3293529)))) (node (node (node (lf 882795696314450053) (lf 10939531280) (lf 1044942872669519940) (lf 882795696314450053)) (node (lf 9076653869361651925142) (lf 524328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 138546787385408) (lf 8389369933) (lf 8389369933)) (node (lf 13798732086115580952630) (lf 140746615734280) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 115460667523219) (lf 112155286634531) (lf 115460667523219) (lf 115460667523219)) (node (lf 1597507) (lf 17046683712) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1130538755527983112) (lf 15369543845) (lf 15369543845)) (node (lf 141304358953199) (lf 90164651393044) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1035927981061849222) (lf 963880284506996808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679563) (lf 1080973869248479272) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 1130538757407031332) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506477) (lf 140749300858916) (lf 3506477) (lf 3506477))) (node (node (lf 96218744414351) (lf 14362001424) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 7822239241346715402292) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 138004279394392) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342691) (lf 1062950678941237304) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 1044949469739286608) (lf 11208351879)) (node (lf 499755) (lf 116559775957036) (lf 499755) (lf 499755)) (node (lf 12986944728738600517712) (lf 1080973869248675912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957968363702) (lf 792711609138135052) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429905047) (lf 1080971124496269356) (lf 14429905047) (lf 14429905047)) (node (lf 125907840344261) (lf 117661971955796) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 1130538755796418572) (lf 16577847527) (lf 16577847527)) (node (lf 1157564759124410608) (lf 140749836845076) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 7181017131) (lf 1135019269370642508) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114897932) (lf 136353803845672) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368015970476) (lf 138001058758712) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408193) (lf 1044925280483328036) (lf 3408193) (lf 3408193))) (node (node (lf 16107577516) (lf 94564442800144) (lf 16107577516) (lf 16107577516)) (node (lf 134155184283844) (lf 1117002670830846004) (lf 134155184283844) (lf 134155184283844)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771)) (node (lf 3408241) (lf 1044949474571255888) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 7674728341350577111096) (lf 1597573)) (node (lf 103916265447589) (lf 117653516058640) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210438565960) (lf 1135007169977516086) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641320629) (lf 747672309632122888) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (node (lf 4362575917) (lf 12080119860) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 136353669709908) (lf 1892547) (lf 1892547)) (node (lf 1153058410180968632) (lf 738668406630416398) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 29140078370853) (lf 136351522775092) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 139654889193596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 138004682096660) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293449) (lf 747680006213517334) (lf 3293449) (lf 3293449))) (node (node (lf 130303739125901) (lf 1135024766928781398) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783577290) (lf 94564442964012) (lf 130856783577290) (lf 130856783577290)) (node (lf 140203907735727) (lf 1130538758749208632) (lf 140203907735727) (lf 140203907735727)) (node (lf 3457357) (lf 828759099599945766) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 94568939094032) (lf 9003083065844430651448) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 963886874261880848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 112156629106752) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 8560117987306438590472) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 8523341879) (lf 131953610063926) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 138000521560072) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653533) (lf 96766553423886) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526040113556504708) (lf 131952334995520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1080963973643681832) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 140754333909014) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260709) (lf 8560036937906308562980) (lf 3260709) (lf 3260709))) (node (node (lf 61026049777679) (lf 138555109695612) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 819750796135940142) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171752) (lf 138004547862598) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539291) (lf 140748629000230) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617319431) (lf 16644595728) (lf 9076861041537218084932) (lf 2617319431)) (node (lf 1515577) (lf 14362001448) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 7896125307828606435400) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672231) (lf 1153035862943596552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1243039680132456452) (lf 117660831105064) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 680003) (lf 13422559304) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1130493675819008012) (lf 7986815079) (lf 7986815079)) (node (lf 140204310388959) (lf 1098968476816801812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112241189) (lf 1144024269602144328) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663115) (lf 954875276826345512) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 1130511269750145062) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391797) (lf 828752497295687716) (lf 3391797) (lf 3391797))) (node (node (lf 131403384938639) (lf 16912449552) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 9297978767246163886132) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347121) (lf 138005219033176) (lf 141303419347121) (lf 141303419347121)) (node (lf 3342697) (lf 140749837828152) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541129293831) (lf 12080144436) (lf 1153049061915164752) (lf 22541129293831)) (node (lf 516123) (lf 16644407340) (lf 516123) (lf 516123)) (node (lf 1585320401457315920) (lf 9298239987019668127816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372058511608756486326) (lf 792723703766220812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1515671) (lf 900815587817930787) (lf 1515671) (lf 1515671)) (node (lf 125908377247941) (lf 138552693194836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1130504671069667342) (lf 1908841) (lf 1908841)) (node (lf 141304291852528) (lf 140751447654420) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 15772000427) (lf 963886874261880899) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 139646433230888) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574827) (lf 16845766744) (lf 69826572574827) (lf 69826572574827)) (node (lf 3522881) (lf 140748494782500) (lf 3522881) (lf 3522881))) (node (node (lf 12148170899) (lf 95661806960656) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 7896161325630509187124) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1130538762775740532) (lf 16443662515) (lf 16443662515)) (node (lf 3195253) (lf 140751448440912) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1044936275599605816) (lf 1597575)) (node (lf 1098981675520925874) (lf 138546787123216) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 778333) (lf 1080963973644025910) (lf 778333) (lf 778333)) (node (lf 139104933028069) (lf 828759097586679816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017446539126980612) (lf 1335392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 136355548889184) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 6125057700878335901710) (lf 2072827) (lf 2072827))) (node (node (lf 29140078338053) (lf 954863182198366262) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745223) (lf 136350984929320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621449416) (lf 1130493676490096662) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244303) (lf 140749300744214) (lf 3244303) (lf 3244303))) (node (node (lf 103915728511117) (lf 131952334995552) (lf 103915728511117) (lf 103915728511117)) (node (lf 130856783577230) (lf 7822320301741961707564) (lf 130856783577230) (lf 130856783577230)) (node (lf 16040943791) (lf 1130517868833275972) (lf 16040943791) (lf 16040943791)) (node (lf 3211601) (lf 96768164036646) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 10939269136) (lf 107758045675588) (lf 4630683653)) (node (lf 135802102669479) (lf 131948912312336) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 1080980466318344256) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 107214463729704) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114325167) (lf 13422362688) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 1130517864806744072) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513899808129212) (lf 1153029266276384782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120682653817520134) (lf 138549404860480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 6442975272) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 1130511269615927332) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211559) (lf 882802294994272292) (lf 3211559) (lf 3211559))) (node (node (lf 97318524510375) (lf 11543085072) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 7896125293534955274286) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 17181925446) (lf 141303419363565) (lf 141303419363565)) (node (lf 3473761) (lf 140748629147686) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 139646432993296) (lf 114355115524166) (lf 4764852231)) (node (lf 35737953542185) (lf 16912449576) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338135) (lf 7896161336625625464904) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440055) (lf 1107960283043397640) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1252047976952643590) (lf 16644595752) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130511268005314572) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106302) (lf 114361021104148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31338833158153) (lf 963882483530252364) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 1135019264605519912) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 1130531060959739942) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178809) (lf 9076626836764408348708) (lf 3178809) (lf 3178809))) (node (node (lf 8781505959783715651726) (lf 109955994943504) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 1080962874132135988) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 1130533264412213352) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309933) (lf 1062957276011003972) (lf 3309933) (lf 3309933)))) (node (node (node (lf 79791760605864921497911300) (lf 13087719478) (lf 1099005860212703320) (lf 79791760605864921497911300)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 954875277631717452) (lf 827459) (lf 827459)) (node (lf 141303956300009) (lf 738667310608580620) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1548429) (lf 1144021519413788718) (lf 1548429) (lf 1548429)) (node (lf 8412634141899923931268) (lf 16644751446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 140754333843470) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195139) (lf 140753326931988) (lf 3195139) (lf 3195139))) (node (node (lf 1417261) (lf 1080980471888609364) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 139654620758056) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 138005085290612) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227973) (lf 8781587017975575740452) (lf 3227973) (lf 3227973))) (node (node (lf 8929043885775664726162) (lf 95663954444304) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 9371900851529957670964) (lf 135804116164759) (lf 135804116164759)) (node (lf 9224480056519836713138) (lf 792711608869699592) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342709) (lf 134152230699096) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p35042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ed48f6831f1ef147b68f68f7905a60fd48f1830aa3ef3df48fb815d00f63d0c79991fb1ed6136416980711e1601447bc83f506161e3c3dc87d509f547ee2d585ad03da071c7bf51f7a3ee47e619b8f788faf1c643b587d70a0146e626d82292372457c8f251f7a3b63dac26c805123eb475c04051f390121c4c04051f185a23de476883f507b60c2c17491efa19e1e228f6c15b01f63d528f5c7b90e8547a621b8380a317462c3bd42e7834202ac1ac837f1eca00d417351e7801e00642548f7d095a06847b2837f015547962548500a3c7477428051e18a02477e8b991dda28e1f428edc0311da1476616884b707b20ba28ebc71923ab1dac3c8917288170b4c1834409881210d420551d3878e101a8e8c0470111473e2f984cb094947361ed82e8a397470c8e280e0a39300d404051c785a60c2c06f91c5844a1e328e1c4e307f20c2a8e0d19f00b21c5e3ea808104a71ee438b425184a20a1c12951bf8086461a8dec4bf0d12146a89ec109227946ee31981f90ae546e608591b2a36f200438f51b58216056409e9165010146ce26d8061027d46c62f9867d0ce546be08580c9045204fc07091ad8e8208963f4872e844308941408220a357119420151a988d2165436e50d7857e435a5c7c299052a0a5c5c751a7886610b415e86e0a34b196c889463d821a01240974637869e0e622b9c63d091a18da2b7c573091615ba8d1c69b089e02748988541031a468640a874d8fe61d3204bc39f072e025c05b47518ef21d428cfc4d90a0146760b681bca337133c09b51998a5216a28cbc5f30c6946562f984cb0c69464e15d824aa323122424585a8a31f131c1bf8572a31b1dac3eb518b90121e1c8b94fb589b2136c7da4123821200e40c28122a313023c05b5187811e02aa33ac6a10d3e1bca338c671092a19d20a8c10f09e605423aec8070eb9461622a83eaa30719bc3368249080946061208404a2ff0f242ff517d8f121fde40587f682eb04440ba802aa2f745cc8ad8082a2bb01648ae5179845604fa8bbc01d094945d6273917385a60c228b8c6d50b5145be0e681eca2db0b4c032830aa2d71cdc3fdc7e90ff545a60fa8292a2cf043c27884a4a2cb428c389516380ce44e28b0c80b0e29457e85187d0a2bb0b4c184807f22b71e1c4048712a2b30cd418d8cbc902736541038d188f470f8440988070f45427e34d909ea2af13a428b515584fa1db440e8764a2a704248638126a2a30ac4162514f85321aaa8a6c4490d51452e16882e6a2930b4c182514790121e1a8a2c22b1661450e08481228d571a6c35546a98d361aa289fc6a3227d450616884ad064e0b9a89fc5f5088144f610384af007a049289dc4ad0656140239ec2610e7a20243af513982e6025405b51378c5e1af2210c42108e544d622882ed070544ce35084670cd61b82885c2b1221518663158619094944c614f85410d5d44be14c844908be44b623a842185920dbe3e087c30ee90dae1b5842106dd44ae222841508dd44a634f84530c421b02893c44f0a76427a35fc4570d7d44961aa86a508d2166c37182890a61448e34f86bd0d7e17cc26284a4a243043402284cd043204d2380c00d0e021bfa1b9c09306e602aa88fc6a10ca21b8421a85fea23b11d4366911ba1321eea88cc2bf0dc9445e2618518a22b12bc091423d821e08f40a75113857a1b7a1f2c07501f90f8e1f183e5088143b608784ed0299073e04a81cf016d002e005800121d944460fe8292a21f18a4349510d83ea0932885c299059144260e2814ca1eb1c0487a47ad8e6a1d82382c7050f5a1062883c10f029d1b9635086e48ec71fa43b15105838a43ba87fc2d921fd440e16c810d009a00aa880c3c7088143fe18183bb060143f61ea8418a1f71144220473b8012000439d47fd90161c9a3f0c8090fc11c1e38387fca1f31cd43e950f7899e013417f50f58e4e0342879c7b90f0543c62ef81eca1df043c0a4475988b6110239dc0d50eb2106239ac80b0e691c2e385873a8387070c0df8292a1db12b428090bd05d143ae3f487aca1d3002c00090c305d1439e1428104a1cb04142198292a1c713cc0a750e1821e054286fc49b0c6943760b981dea1b711441f450d9a19611d286bc6a108d2169c37150d58a6606221f7c45507dd1ca63f487288fbb20043ee50d38be618ca85fd0c1082d1d6685f87268e231c443ac50d18d3e1afa867c80b0ef943363ee88010efd1e9e40e87a68e9720443a550cba1361ef2864c6e90dd6314a863c7830f721ce2862c457070d430e20c90c18efa42fe40587aa8dbf1a8436f50bd8efa202c3e94479890e11e43ec50bb8a5215aa3f8c7f10b71206e0b981da8a3f1224337451d8a3a122428f480f89de19ba386c80f0a7a1c343f785ba8fe3206c40e87ec8e1f1c3c3f850b9851a078a85bc11102260a4a85ac173035942ce34f82a90ace1b0211bc2af046d42c63878721018542be85282c48eaf20443ab50ad85b60b74220509da13a16ea855c53d031942a60fa90a782e60a8414950a5a1361dba11bc1f3046d428e404873c8f8f209416287778e221dda37ec6fd0f8e121a3aac7f30ea91d4e40e8752a1430f1c1f5509f8b721abc84ec7ef213720444075099903a206a84bc2a1035111e640487c6859b0b24165c81b103a1db2136c2cd04da0b2a23bc479083e11da84ac355072d) (ReplayFast.packedGroup 6 0x3423c3d1f700a201c47858e0b1ed6482c34186891ef23e0c7c083f524421e1c40487a9241d482e78584ed1ed63de491983f51e86171c7bf8ed109be03248e352018062482a8fbcf6b240201ac79984e71eaa01a4785822905a601448fb520ba41601f290ac4bd0a5216f42b6521388f645ca905c7190ed61e4420552019c163dac02880fd00e23ccc7aa81592401481601891f2a3970fe411691ca8f630a9410d46ff84524822001c0031c163dec07d80f51eaa3dac37f8f0b240a3de41fa8063067a1ec47b25205844e08a490246ff8dfe018c0448015008e3d94768920b1ef23ccc1fa84ed029e089c39852118cc20942902d2051e65193e032864ea3ff47fc27247b19da21cc606483db01c21064398876b0f61482e7aa822909ce018c16991f79ef20fd4185878d0fd21cbc909430185b20c028edd173016246dc3c54f7d89d6145a3f5c43b086e100a3c1c28d03b11cae3be880b00ca488a37fc0f51e151b1619e920a80ef202439540039ef601dc0014309845204fa03bc07724223d5403b8f6b00b21b140ac8f3306123d0a363c2d9009648ba03bc6c50d8e3ccc0ac8f551ed601647bc80771f0647ec1f980f70f1a3b4478587e9019208cc39780e080ef3d0c02c8077094e11fc23d84eb0f06145c7be84b11f0217cc07b8f0b07ea0c2c3c7878d0f721fa43f5872f01ee3c2c27592251da219bc064822701c11b1e7b58f4300b24852362cf6b23b6016403b847b23e9193e8fd8f8509c901de37f921100ed192e1a7839c80ef47dc7aa8f4302b23ccc37f80771ed60c26276810f029e089c8f68f7f06121e3c3c387b9101220143d48f79243e3e0c1f984190836192c22286c50d8e193a90fc67b04923e0478583f5241f483c20c51f78dfe48a48fb8f6a89cb042c27251f78dfe47dc7c19231243e3cca918cf4300b20c243c388090e260164901521f80ae08ac90f9208a3fb03dc78550f58efa0f6c40587ab08391c7e29185448dff1bfc73e8f430e3e48e479981591eaa042c03c80771ed6139c87a822723fa06cc0a0921f8e8a1dac3c89230a1eb0b4c135820101ee3de47688f0b07ea032418590f50f1147f690f81ec8dff1c7c91a807900ee1bfc7b551f18982145a37fcf3309ce0b4c7a181591eaa042c07b8f791da23c2c06483f523e20c2c7b287890f1e1e34260804b10161ee43f487c90efa1bfc3f5872f001a0384045822704660b9c7c18f7d09d647f428b92250cdd48ee06480e0a46b1c7c03b8f43242b47b47bf84ed021e05340d980751ed6485418484df246a3df238fc71f1ed548e605c8f431d5248de0e290ec8e3f476c38f523180b245d28f5c2d30466470c9048f85a3d61e3a38fc71f1f0601647c29230a46b1e3c29187b90fd6160c2d592338a2e14742608342a463138c8b9522f86fe0bfa38fc71f1ed50df61be837508811c7e38f8f3300ae480690080572405489e2328440a407476c04051ffa3fe1d128f9d1751f0b47cc3c3471f9ed6043c2758059029e089c1248f0b1f0a02040028f7907ea038439787e90f1a1c7a7c2c0590e321dac3c8871f9e860c268f68f7f0107137c8b940039ef6000c04183090e3e3e1479992031ed547568ea8744a4073e0c02b8f7923f61e1c404871300ae489a38fc0831f0a3ccc7a181591eaa015c23f847b09d61e0c7be84b11f023de47b5871f23620fc4901830a9f0b13b47c28f78a45b1944252522180b247ea8bdc5f70525091e23486e48487090c123829281073dac02c847b22f5000e7bd808300060c2618492288007000c3c18f8324423daa915c80b0f92121a90ac4bd24291e0e25e84eb24291c1e3838782a417130428d4f85821e05347a181c51d52014c7c284c1097e3d947c0803523b2350c03e4f85a4163e1211ec51d243e3d0a001cf6b047a000c2768f3302b248a2001c003245348447aa400380b20b4c0ac8f331e86043c001423d9ed60c247aa823d09d63e0c910c0591ef247ec901c78710121c4c913423d9efa3de47a18059244208f479984e70e3e042c02c9203244f476c03e52258d8616ac2e38f7f0a461602901c2d30e2a1c64405876b0f921e448fe920306151c7e11380590e3e3c2c12092219f0647ec3c388090e2601f401a8f650982488238fc05905a60fd438f830aa4471e248ba52218a2e487e2ee8f84a3fb12342f78517090e171c8fe423d80b20b4c08784ed047a053c7858227047e3e0c8e183f90e3f1e1c3c688090fd21c4c397807d000a0382184cf6b00b20b4c0ac8f331e86043c2768003829a47b40e281b31efe3aa426f83090f0e1e2c40488010e261c7c058800300f945e6085805709cb13948bc521d8a5215b290dc23f029d4866168803505d1485690a8516a42f17cc3598632a42b173c7c2521381c2032476852118d163e12907c3dd1da145860bd82929a8745843be464f9a863e12325c64f0906192a6a1cd430d0a3e042f8864d0c96137488e520d806a4762041c0831ef5482e27685dd0a2d482608584e7027d481e276823ca40b13b4883520387e219ca183c78f23d604f2041cf6b060e3ccc02c808324031c648ffc76b0f2245d28fec5231efd0c1e7b580591ef2020c38c876b0f2247ec7c184ed021e0c1c7858249029d47ee16984e307e60c2a8fbc67f1f090c1e16983f5060d47b60e390ec9f6b01448fb8e0b00d201ac7b58f0b1e66)) (q (ReplayFast.packedGroup 6 0xc6c7c351c78f22470e3a2813ca3833d1c0ad8f2aa373071c8dac4f10299468e8d18f6d06223d9a8d1c32506323d8a89bc42d226d0036394800ca3070cc418c8f6ea26f10c41cc5131a15a48e2893c4f32305445627791c2a1c7018c8e350ab80ae46d27c1c32323813d9634d912689cb136c272430789be0c1a40ec057243d20460ad91b890130a7c8d14807853e42aa401c2d921c51fce18f92288fd313a47b247cf80ae48923e6c2d9239d1f2e03291ea8dff019437f47c3821244523e0c69b22611ee634f91368d631a6c358412182120482093c109024d0496084812485c70b4417142e585a20b92175c2d105d508de12c82368283042c0a0430b85a60c2a09ec10b02791b2634e86c88d971a7436546ad8d361ab2186c2d306191abe34d86ae8d9b1a7436647b786563e0a3bcc679242d1c8e3bc87228f331f0c3e0476b8f861e62384c76b0e111c6e3b5871a8e331dac38c434d8f720d323d7c7b90f5d1e3e3dc878e8f2f1fcc3cb47498fe61d22390c7f30e411d1e40387468ecf20443b3470390221c0a3cac8110f291da640e87688eb720743ad47b58fd2200a37dc8090df5121e3e784868f671f3424347938f96121a215c7b708551da63d9842a8ecf1ed4215434d8f260d3213ec76904f91c0e3b3827c801b1c0c00646fb8df60032384c7090019020e02f8082a403019490451f9864248828cdc10d233545fe351917e824712d409151a98d4246a28bac06522e91afe34f86bea27b058489e511789da445a0e7c06f039d17fe35185fe82fb04440be46dd8d421b72370c6a10dc11b8e35086e2829b043c0a6414b821e052a09bc10d026d04d60868134826304340984133821a04ca17ec2d905f90c0e16c83028a631a9429846bd8d3e1af235dc69f0d751ae634f86b883ff044c0ff43d385ba0f4a097c10d025d1b0634f86c085ff0b6417f42fb85b20bea7a1c0711e853e062348f80a3cf01c490351e380de48da899c2bd226543de16c90f6a167115c859515f9e623d8c26d8148a213017c0328e9ea1c70de417f430589b20b4c8f183049ed70f1c2014f0b8e3a1dea0a4c32b22bd000e0a480f5000504fe26d810b21c604fa001cf0b0006018c7b541b180d6043c88441ab83560a0c0d851cd88620e728e5c06b011146ce2cc85e6a1834764860841ca35f16b427d51ad80c2042c91d91ad236542a619591cc9f0700fc8e646c7898e1b1a7bcc2bb21513d5603591f68e8b1dac3a2430982b60c22799c0b703ce46240f680950bae06ba768c34f07093aa627791e68e5f14a484a4003800603ec0a4414f88ce4462001ced100063dac26c8f551ef2053c799815b239646ba0a7cf6b00063d547bc831f1da213641698149021e01ac8e58f0b01920fd4754830b1f061e3427987e90e5e48ec113814ea39703d40a451af9e160fd48d751c385b217cc8e7859d0ced457e01f913b217a4732272c15b09ca438e8af85009e87043c12490e29d530b4c8e54e7da3ba13fa705c43b08190526705814900b23daa405c465080d05260018e0b23f205947aa80f702911df6087823f09e6052a0a4cf0b02923b42173c10f029e053411c81c28293000c7058f6b23f20574799810f02ca3d547a1814900de0b9c7c1823f09e648cc0a542e78006382c8fc815d1e6601bc754800f06460b4c8e183f90f12480440580b90efa0b9c73e41499c1603240018f6b06460b4c8fc815d1e66043c0b28f551e8647dc7c191c307f21e343f4872f01c2089c0a4814ea3ef043c8fb51f99c16000c8fc9202a47f0f8491ec7bd0f4320443d051cd85a212b48e6520f85a6483a91cd13f0882032c1e9518f8342463a918c4690881480e7058f6b00b248c490142e985a20ba291ac10b027d0c2608584db061148ce0e3839a8293052427881c507350c1e0858083036e0c1a8f3c6cf0cd93ed605c807e85cf3d0c70580030032479c1738fb4a42f131490b52318e321dac3c88003245f13648b952298956467a911c0310101486e059802aa41f0fd418551df89b2477a8fbc4f32435463685e919ea23b1c648c684fe9f03169c88c47c98b06121c3f1880b0f913dfe03091ae9ef711441f5423d88c24472001cf7b1ed60b4c9118051047a48a4705806900d63c2c79984e700063d5434186891ef23e0c7c083f50466483a7b2c5c70a31000e7b592232452382c0358f3309ce042c0338ea900d23c2c02882d31ef608a400184e909d63dfc7c181b707f247da001d2232452382c0358f3300d23c2c1148f6b09ce042c0338ea900a20b4c001830f1ef63de418983f51eca3d0c26085190b8e3dfc0db91f6a41f17c4326920f100548a67b5800306423de2912c20b243d1f6e40587daa4473dac001830f1ef20c841898e0b23a23d928fbd1f702810e7e1a7844087370e6c21b839ea43f0564115873d09c9483e3f4878d06192006058871d90121c723f2c8010fc908f6001830f047a3dea8fbc7450ed61e441864765811602c2393c81d0eca09f2001c00323ee03ec393520b819247f61ed803f01a91c9e7bd87270005201615082228f0f17cc33647279ed61e1c79984e71c1647dc39386830d123de47c18f8124420fcc2f8878f0f722014326823323f91c9e8fb80f70f0e3ccc8fb80511e16382c7b584e705a63de41fa830b0f1a1fa4397878910161c9c768803101920384113826b0402) (ReplayFast.packedGroup 6 0x1e24867805d05ca27a47658ec504520fd407142e585ca0fd451e841907b20f6c76b86851db10b96762803f07b6476420e82e51e2a3c4c1d585dd0df5285e1ed82e4941f11fc18791750f1a089402e833d1ece03ec07a8f511e0e3b344fec3f5247527a63c690eb0f12433c01f83db083a0eb417246fb8d0a2912183c47f02ce0cf47b18f6d061e1bec18349e5869e0e0237dc0f51e12017407d8f531d9e08a4398873f1eee177433f86f703de07b415f86cf0326078a183c47f02ce0cf47b18f6d061e000c73d805d021603d478486fb1d9d059e0b383071d55212e15e8292860f059c23f830f1e6a3db451280fb060d0c262e581ec860f3cd48ba91470fa201747c392431eae0c1c2808f8d1f1212ac7c7918f1f15059e23f830f02ce3a7c7568ea7144a442407a8e9b07ea0c2c3c8874506123a8a3a3d0eb0f19106e8fd83f323dd059e23f8341008e0c3c001841b1e6e3cc402f84d922e61e348a390eb0fa220cc79c84c701ea3c041fa8167017639d41bf90fd0605059e79883f508fe0c3c26c91730f1a089403a89e51096059c3a3877104da285a425cec72476097450b441b81f611fc187841b1eb23dbc8ba878d044a017407a8f0f1daa0fd46344833895216cc27d441b88fe0d0407a805d144a0c3c00188330176212c7a98ecb1e0a45d41fa878d228e089487587d12476106420d823307aa0f741db8f5f1eba3d8427d877909523d6a425c30f02b6212c3e889e91d0208a47b88e7a93d33c247888e72909701748519147061245d4784483388fe0d0407a805d061e000c419815b1ea63b2c5078f0522ea0fd43c6884b044a43ac1cd923b0832089c09d83dd13fa44547ae4833868227ac4f2839b226e473c4f38833081e278c17683eb13c20eac4f485cb0b22162c3e68694a3df1e348e2d0eb08353a8e07d8ea28df700fc04683610df5283e7828f5f04a208cc1fb8a0ea1eb43d43db46fb85a203241ed86fb0ef60b927a8cf0704523d4273ed1730b6239f28c7c5f30cf23aa27b9d14722e93c461878f0d0fe6140c8f28f130b563c4478a86b3231d3dc602e813f246a3dc4255874321461e3c3e891750a063dcc2d5918f0d663dda7b8c05d027e48d425487431ee21e3c8ba51c1a3de468a785c0b11e160b928d1c03b240539fe25b82e89cdb3a0479e4a2589b6139c7b7481189d61a0c28d447f9cda11fc02180f510223a6c7558ea707ea018c07d8e9723963a8c74f822909ce48ec8e2830a90232044736847f008603d407d91cb1cfe28947818f4500be0fd4205878d044a3cf47958ec918d308a491d4a259cda204423f80fb0086472c73f805f000647045128ed31eae3cd4064822922ea1e3411280dc944b017c1fa840b144a0e6c3c685c721d6468c63451c1902203d4736847f01f6010c8e58e7f1e1a3b1478091750f12433c8e084c1097e3c1c789803f23b139fe7a08e7f23831fa41cd4e7f9ea63b3c7b684c1097e3d8c1f7822123fe3dca408c81100d639fa8d1c3b70835204607d8e6d08fe03d44088e9b1d2e3a8c7568e9f1d56491c753518387ea3dfa408c8111e0a3d4c7658f571e5a139c1fa91a29023460c4088f311e6e3b1c79a83f509b2468e06490e29023016c11488112486056c7b78ed522ea0fd48afc78d044a48ea408c22924123dbc7b68ecf102248848af51839e1a3c247628f0f1e02056c26d91750292451c78387d10d8e47947884e818452482273fc47f1cef010c0444e6d800639b48d1478789d619ec3c34e6d8006460c260839b0fd2490262bc10f09e2441c01581fb019d288e8e08f3c88ff11fc07a80032346288c7368ea51d363aac1b08ea707ea315c74b83db18be1144738c3e908760e0a511ca23000611fc8d180f5073644dc8e783e91ce239dc7b38e7f01760d845104e77a4723a041fa8c57144a02ec1d78e770b8e31a2740cf631cf63a0476752399ce63c1c7628e8186c20f6c62a4e71869e0e0a511c00301ea11fc8d18e8100b603ec1cd9137239e0fa47388a231eda3d9c7c38e7f0076480c8c5c4d9231539c605d8e771cf639c47bac06b2371288e8d18e8114460fd45124a239ec63b3c1ed8a229d0339cc7878f091e0e136402f803b2316480a39fc3f507ee3dd223fc0f508fe48e40238eab1d021cfc7564e819d363a9c03183f509b20c2c3c682251d2e032406f447f808e11fc39fc4c105fe0c04228839b069e13a41c285bd0a31141617f82fd09960faa281c50508f6140a23fd239008e03d4001847f23961cfa73cc3f508161e34112923b1d911cfe07d8e7101761cfa738ce731d0239d47388e791cfe491e0ad822907ea46b239fca250e7e3c041fa8f348e7f017c8ba87910e8a1cfc1fa8f5706123e1a39fc78b236e017c739808d015d11fe07d8f091ede39ec7a98ecf00b60234064803708fe472c798447f821608a4184815b027e1cfc23f8700a48b131c76852439eae3e1c0ad8f34a473474400e80472472130418082ff08a20b641cd84e90d8a14642de8385087614b4252861507d549067a083191e8948e68c18002a46f35042205213a426452a919c0bb1ced48a685e9216a44b485c256803f0fa6433c17452218d8e3dc290fc3570739485e25684fea41345d4903cf852401480e1b09140a3ff0f6c1058be69f1b3cd48ff8f8ca38f471c8ba51eb898e0bfa8e7c43508760e628c1d1831eda))) (q (q (ReplayFast.packedGroup 6 0x58c84481ef0bba424a782c5df03dd068e02e8e671e0e40cc0d18fc302ba3c12783c05d1cce0594782d00b21123c060cd8eac834737b480581a3033604cc31e84890916084417381c30032052c0be823b05253b660418ed7a2b601f20d1c21703453b56030822924693b4e26681349d9f010418a812521f2467a766c42d080d3b2e15090b49d8f03a40674ec5808a01ac3b24ead898604ca51dc03f14753aae1e392269d4f11447684e7b808212ec51282071ceb1e143858124944b0f6c174405d80ba402a0d1c1a3025d1e2e83c90570982200a3b2c4ed09861c06883814d026a3de409940b1899e04d202ec05d1f8601ac0588a251d42415c3b29080816301747e18f75211a01ac3808ec320d2017c041878b236e39ec74a808d1d4e41e405d80b1036643bc11380f51cea3ca2753d08100ba3f0c0358ea120ae3bf473d8e95006e1c047618f75211a41a40418789219e0f6c85482e92112129c2768ea5867e3a8e2ef85189d43011c19d80889cf71c04761805d1f863dd4846906901061e24867806b1dfa010c0448a25067e0cec84490810f6e415a512c05d1f861c045124e79899e04ca73ac7011d8601747e18f75211a41a4041878d044a3bf4064805f01c2285e1fa90808e13066c099405d81ea3ca48348efd21021c243808ec300ba139c23f83f50f1a089491d8229142d31a623f83f50e0b1c143c64c578b5607b251ec045025d1c26840870921120c7c8344709a1021c2482b8765862641a2384c76520f2177c18787011d8601740858efd008e130446a88030a3201a474a84d320d23ca4046803705a603241fa87090f220c323b2d081063241a2380cefd00ce1c043b2905711aa4224023808920d2420462b830f01ea3ca403183f508fe1e34112923b044e03ec819815b220a3f0a3b2c765142d28ee1ed872b05d11d96634830f0e02019c6f68a3d1f2601143b290891476315c0ad8e951f8606c40e2848921de04cc09a906903ea06640c88293048a3ca40f68063077e45cc8e090788ecb0114634830f23c60cfc2618fc3210241a483c813309ce066c74a83611dfa1d9473a877a98d31c040338089008a3e4c07d9033147b05840a9908923c63f0a380c06721023bf4380908911aa415c01f8a3d008a3e4c25d80fb2066081c09287370e52482c6344a3d80ce02241878a3c91ab011c19e80888e0303d462b90811dfa052482b8067008e022483482d3061e28ec74a80371e521024064847f00c60fd473c878911aa3f0c38081c5011602da51eca3d2112478c7e19069210239e627380fb01ea40cc79491831df928f651e908098af134c26d81b11f8528f683484d918ad28ee73d8e7920f228f4047804300ce02241878a3b1f2612bc83484d909fe1f447b98fc31d3f071405b4a3b80ce010c044830f1cf639e483c808f033602ac099848905de06c482b8a3b1f8539ee73c808f0086019c73d80891f26066c055813305de11644f24e79811e010c0338e79011239ec7c9819b077602aa73dc161142d39e6033804301120e4484684d5061e0cec83490572102315e62b8e75a28e11fc634c0f51e51315e25687d1233d28f680580670b6242340e691889477136c51e8a3b242d28f63e990cf21021edc77e4a3b8b5616c4846916f2015285e07d9032941f136c0ae813c8f3f015c0ae92228ecb00fc50b4747947a29042078a3a8e7f12b48c691a283af075c8da4731a452468a1e8c3d10bf6033a37dc747229111fe031920e837f184c25240dd837e03741cd8f751d4106fe06e8c6900d613b4883822708fe0c3c00180f50e6202ec0df805f073615d48f68a0f1cf23c0a0dfc06b09da441c0a6833d061e3db47b18ecf1e123d0402d81bf0df51cc623f830f18d2037403584ed01ea1cc4043814d03660e6c2ba91ed1e061cfc1fa8a0e8e7f017c205884d0f16473c8db876518ad1cc607a847f01ba31a4035833d1eda3c247678f6309da053488381b3061e000c1cd81d107b600fc02d879f0df739ec6a082270e621bec39f479f811a0d8478543b980760d841dc479d88e61d9c3de43b987721e7c3ce90cf228e484a634cc691cea017c001847f061e0d040238e9f24663d1c7a284d922e61e348a390eb0fa220cc7a484c706fe0c0c1ea80f508320fd47814e9f9d3e3e1c73a847f00be03741cd84f100d60c3c07a91071daa3c3c11383f522be102a74fc47f06820e6c73a80dd09e2017c23f830f09b245cc3c591b7008e0b6403580f5029a06cc058808b239e315a74dc1f504353a5e279814c9d0307f48bf4e7598d23d02739c17b094939b621a843b073931a606e8a2580d646e41cd4a0f9e8a46e47c449e989b212b48f046fb81fe090a20ec52f012205f2183c0e70055038e85e84fa81bb038c75080e31e5611fc18780f50df603ec0718f03060e0cf48ba8f3f0f1a089487580dd07ea107476446fb81c63d02183c30f14463d047818e6d1e55037602e80fb01ea03720b3c35f2281038e23f830f02ce0cf40718e9f1d563a9c752910909ce03d474d83f506161e348758306883b0f6c20c430788320f6c74b40e388fe059c19e830f01c63cc479a8f2f00be03d478083f508161e34875841907b63b1a071c47f02ce0c3c001830701c6283a172c5c722ad038e8ba878d044a017407d80f501c603767ab8f0d1da608a406480dc81c745d43c690eb044a) (ReplayFast.packedGroup 6 0x4692876c44d0d59430e31186bca153131490e50938286464a847c5590a9a1292846c2b30d9542261d785b8a1030a7430486aca0f315ec366506983ea087a82bd0a50d5940ce85786aca0170b147e1d0a50d5d3ed61f5843b07093e4e78383669f1b132c17f4f8b829616841cd4f8989e2052a7b8c597057e076c03781de9edb48ac3c44f65889e1ab27b1d0990d993d6e0fd83cb019d3d4e0aa8fa09e73426c3564f31878e1012797c13b04693ca6037802a8fe315ec3f84f1781da102278ac3af1ec93c4e2ae90d08fe31fc43664f11a27e18e2787c28d035106ae16f81ab0a660d9a0d5c2df21ee0da404d81aa9e1b19243654f078ed6205a77ec4cd0261385e40a879706d9380e26181309c033bf4701806500c63802701cefd1c2e01847014efd80aa015c02c8f169d87015c19084e70102456c1854e6787b600fc86182e88f5b130c38ec0450265067e2c382090f5901f60208587218e476202ec05d1cce3cbc0cf807d20d20174733839120f20c7438e475589ce04f238ed00b0eaa01f48f18fc31eb61c7402e8e6723e641a23aac05d1cce3d4c834805d1cce3cbc02e8e6721120c8c26c91d70e3a01740408e6684fb136c02b8a0f246a07cc15a81bd0eaa09f273fc5c50a31350e01892231a8642a26f6c3df1cfd1c7603e819f00ba399c0eb8fc302aa1c747c941d780de075a38ec19f00ba399c0ac815d20661c748444c5789b644ea50bc049026501f677e805d1cce285c819807d1f8605646f64a1780ba399c77e803100fa3f0c7618053142e42240ae84db2016420419b879f0e2a1c4c12990cf21461f548548a0f20ae06cc7838c5709fd3c1e25384af09563e4c847804d1ea13a562678f38942f01f47e1805d1cce285c7c981551bdb00c476180531bda3c4c0404ded9e261c4c8a3807d1f8645d48344a17833e1c76261900b0b8e3c3c8ab45f78bee07fa297c14d1ef2441a205c04b05f901f603e900a8613133c026830284771f5428142398ede0b1a0d1c4d9064600cc2578f3080fb067c2788ec300ba399c6f681c7081605340a58019001e01f42e3908902ca058c8198f93047608e47888293032202be297817c80fb067c0e384f1029601f424585a908d20af418486e080fb067c0e384f1029a003c0a5805d1cce37b403e908902ca058c8198f93047608e4786407da0d201747338053033e068c8ab8f0f2066057c7c98f071d2a00bc04680b900fa1c4c38e80ae8817067c2788ec31e2a42248f685c700e241a479481a31eda1c4c8a3906900ba399c7618053142e102a0d1c05d1cce0c3c18b81a30a313c56761805d1cce3d8c78a8f6d80ba399c0298f5f1d2a3db47c98f6f806602027b6c05d1cce066c0248133099e472482b4f6380ba399c76180531ec53d9e24d848b0c713d8e02e8e670e26451c8348323245d07a60e281e89ebf00bc0298fb49eb701747338f5380b241a27a8c21902693ce602683009e63447403f478ba17a452a0cfc78b211201747338f1520d20174733819f1e5f00c477e4e7d89aa39f20cfc78b211201747338059211a13540cf478b8f16402a0cfc19f23e93c1626083391007012c401458784123c122c2c4bf0d0a1452240c5850902161a785c4bb22953c1625c81249daf0c5c8b9478b9e260174733878b1d2a00bc76b819f211a41a426f91f49db3137c76c4f018bbe0ce428c4ed9805e02fc8ae435186a214c2400c1f5049d1e2e02e8e670f1600b40198f011f251e2e76b819f00ba399c4008fc30f161c4c76c80808f1742342708ed7228e41a43c5917290033b5c0cf908d00ba399c8f18ec31db220040404ed98f1641a23d6c7ad04c13b5e02e8e6700ae014c7e191e31d853a7e7b987128f170174733878b062e012c82b48018e26451c041906885cf06cc85541a38982415a0cfd08d00ba399c6f681a3001e00b474f90891e26200474a804b0092415c7c98efd02aa057c25d8fc3201640cc27691e305ce3b0c0cf80531e0a41e405e807d0e2a433c51290809003402c74f9089005a003c4008fc309c241a476c88011f8641a4270805d1cce015c76b4ed980ba399c0aa8f93009a415c26181592066015c01680131bda02fc05c90791d86177c87881ef036607240b9812903320a4c76c849503fe089c8ea81409db3145c3449081211e47643bd914708fe03dc794480180ba399c8f190ed1d8606cc029808d017201f440087129d3f003c008805d1cce05740b18fc320163e4c026804920ae3a54197906900ba399c76c8e9f1d85068e84681a31d2a3c4c7854f15864641a2789d06900ba399c19090809e173c2c8344f118332085c0974f0f8d16424a785c05d1cce37b478490791db23b0c785908902ba05940b18fc32066402c7c9806f038a43bc0a6823904761224786c1350266085c0c882929e1701747338ded2016478c7e1815502b23e4c81984c3026a04cc0cc819104220a4c0e490f09db300bc05c8ed89e13137c02c802f017e3b5e76b91728347423402e8e671bda068c7c9816302aa057c01990891f86402c81991e323ce13b47618f291e1205fc0cf82e720d21e2c04187890f1a433c39a90eb1db202f483c85df03da050c785851704d6129c10081269e171e2c3449081211e0fd48ec841920ae0f541bc833905f91e2e02e8e67061e0c7418b878a9db3014c76c4f0980ba399c0d18f932016)) (q (ReplayFast.packedGroup 6 0x4d8e0ed935303bd4d8615f86a10cd21994739535f80960d2a739d0b71ce60a4a9aec2af15694d6e5e38baf191605b4979535980923ab25dbc2b1176d4d5e5d7930f19154d5603791f6a6a701bc88353519cf2088a2f5c5130dd617aa5dbc2af176d437615f90dca69f0b641a0534d84d22c1a9a5c44f12c14af695e86aca6934bec111534783360c249a2c45502094d0e16d8396a6630a84998534185421a8415f81e502e606a410890a6a67f03d41a4533d80960c0a99dc5f909494ce623486dca66f01ac877533585da0e02999c53d175d4cc60d4932f84220a4a996cb65163a113429e86aea6570a84984c45926114ca62d184a4a64f19942525325a45a3e02979c54125e54c8e37590d6a64305dc1a8531f8d2e1a44288922ca63b196c7c0531b855e42ba89ac3bb22694c66054931787763b42988c45926214c5615380a903594c4e2ce8350a6230a9c984530f85321f04404881904ea4c363bb82c8a617095c136470980921c2284ec53b075e42748af5309815204128afc53b22bd4c1e04d8ed0a60b19542c6530385de1342980c2ed07dd4bfe1d191b2a5fb129497a814504994bee14681aea5f30f1c97452f7822a062a97ac6550cbe1292979c09d03194bc63a9876ca5df162c2c884a4a5db11941ce52eb85420794095859382e606a22c6c58d0b2612923f8c2b90fe10ee618883b8847b1a7411e52b1866e4ac276ac4e71da939f618d8e7ca537175c94d528789b64a1a92ec29924b9499602b9264a4cf0c849334d438656350a767c4bb1d9d1cfe18d873e8e630c9c39850f5865643d24f4c31513d12136314884ca493132c9245079857241e2974c455259d49161a79244a35f13548d752e7895649aa955c4b925553b5e02c8ed6a3270af48c95203879e480a972c2a3043d315e0ad8c568f3f0cdc3cf4f09863a3c22780c4c11e01068e0b181a2944b00fc512434d85aa0d32786c2b71e194b3615292cca59711a49654f0b80823c2a3aac0650ea943e622d90f8826313340985081889a4202971c32d241937b601f8dec8d630a7c35852b789924ada73cc04d1cf1488622d9220a33701348cd52e18d3e0aac36085610a9e11041e684a4a5bf111c1d58474a21344240c3484d83ea2132786c4631e194b7614b82c2a4930bec22c9248a5b711842395245a48a0e0a794c1f71e514b668f992d78df2435a672cce508811b2684c86cd0d9210a41178726806f0974136400d811a00dc00652d588e64b4e88d86caa5a310b421a92cf8c520faa966c6230d753ca60ed81df011e3ca2787c2a11e1e0872965c5a10cae1b72964c3a301854b1e32c8690a58b01bc0a852c388b20412960c5670d7d4afe2cd84a4a57b110c08252bb877a3b4295cc2bf0b2e1b7a916c65724594ade02481a5026d4ad601a84ad1f054ace01984af1f05283e02b8a0ea56312b4071920ca35f12a48d752af808212ec1744f8588a20d3c7554ed588fe3e1476a52ad9bfe3ae40ae8eaea55708340924e7d80ca39f2954c3bb0c6d4a9e31086bca54b01b4079529f89764a7a950c4bb00824a82951c0670731471e03291c6a53f010494f52a19bda083473a5143808212ec8a15177803e45da94fd14b218e450a8e3c4e7238d436686c86aea53b0ddc87b529780924a5a93dc4bd0d1649ea94dc6b30de145fe026917ea533174c2769282a52f13240d281328d8b13ac36252958fd20e82949c34101114a463418f7ca2ff06748bf528f89863a8a946c0590ef6451c76b528b815a0e62944c15500fd3d467a883eaa50f12a40ae84fea50b13ec85e91a29db31d343b940d5863a3b62006c00d01a94a0e25e8518a50319642014ec387ea3b0a93fc4e71efd49f6248802aa4d3131c023833b24d149ee2e78516a4f31b9c35e52778b32076a93ac6130bfd437e86f856a909b099410f4849909a103c424527387b2234a0d1c0590345476e02f91daa4e30164185526f8a52459a936c2d9068d49ae26b8500a4d30ddc17f526780b2057c040526582b20202931c4930ae12c961158b24a4c30fcc76149fba2a6452a3dcc453054a1ee2382c3f30e0a47ea098c2190261155e20a8a2a8a97152c2ab84a493f327ec20a89f8a4bf0b74202525d8892402a87cc6ed21f11dc637682ab08b64884868861324a91d763ae87708a5b1a942968440a4b718a41f75259878e0fa292bc2d905b60e0292ac5550a921292929c61b0c5a1292928c495091218e2927c34f24920e02926c47701861c8e39187c4a49714241a0524989960c04923c0a70209063e21d8437080d062e0c7826f0315382e2328e0b0741192e1de864aa487118456752419f8a3f2c1968e1ea4730c441948e32a4670ca41938e64a4534134722833520a9488615586bca43b116c87c50fd852e43f2909c4f70d25483e23283a0a417169c0ee41e18cb2119c37041dd83c20a240ee520388ca03a420351ff8dd619648d451f38cb23e028f7c55b070147b62cb91e0a32719ac8c951e1857e1b8a8ebc2cb0d9547562668132a39313cc0a551c182da20228dbc3cf019d46d603790eea32703bc127518d86ae02628c1c09b030d45fe2648132a2bf113c357515b8bf20f4a8a0cf4f201a44fe2648130a23b196c3705115827606e2884c27b041d441626684c90d8143f60b6818c8d63150422786b0a1f30aac86847c1889e1f02878c6eb0b2e) (q (ReplayFast.packedGroup 6 0x1b8c25282870da14e8652c8ab503731d6c3a9813b04ba06e29cdd39b178d4e7e1e39184a7372edc14c82c90ede426c31f82a1273a1ab430088db273630829cec443089e04140548ae4a7371db43ad92e503e23cbc5b95399848e2b1a98ed31d25ad486e05a921aa6d307dc8535357825208827c5cfbb1e4e08a481345eb88b247522b2d1b51f15091e58582470aca11a41df859526d24d5c2ca83bf03ce17aa9abc397069e4d5a9b4caa126d2091c1508b0b0b2a0efc2348b070a261bac2f585e30dc60674143821a84f710c408241b99e5e09ec0dc5395a312003c8c34d6b9fa235ac7cb81b50e4d4e3e150819504354d861508559025606ba876c2bd08d24d0c37281f50d420a8c97290b70436133484a9326892b0a8415e81f50d424b94149821b0256065408284550c661254332824d21da093a98cc633043d433686685448acb091c585856526323e0415f859726c20efc5d7930f19164e36234938b869e0e5a9bbc1e525d64dda9b0c1e502e64ce640d933389e64d8a98cc56516164da4550892308d23e045d7930f26314cb62289334a63319940fa86a105464b9410d84cd26c218cc98c8964a3ab0a8c97281050436029c8ea4f7d844239e41f7492383ea0afc35090a68acb091c9918b0a848f0a649b48aa11616248c12386f90aca4ce473a846905921b8c3b7828704fe426c64f81ed0532403c972821b0c02133435585ad1efa401a73ac2b11515159637c856503da2f167eb88db984209745b946d78c024c022b2c5650dae1b6437c86a10cca327c46d81eb1cea20643bb910b170e4c3c29e8bc5201939d614c915f26662f16187856f2176129c26482ef097a39d246dc1f5054242dc149817703da13bc14c830f1786236c40c877722162f1a5e1c2a1043d236e8af86010f9a1aac3568539088642b4252812b097e39d2368c12b0435159637c829927162edc164876f213611a437082870512327c8af856503d64ccc85d84c525c915960f68299176e0b243b7909b25ca180435585331f124c549cb424792464da45508b0b11b62f1412386790cae196c582856503d60a645db82c90ede426c8af874b02964e5c980932d0da214f43578443089a2f0c1518105013643f2368cb87271e2e4a2b2c2470da61b4433c81ed0ac94c6622890ac8acb091c32d8299176e0b243b7909b0cae2c148af814b272e196c1508299176e0b243b7909b0d4242dc9cc86a10a6615942a9938c848f0a645828247176e0b243b7909b22be11a4372828705124e5413f9318a72b0a645db82c90ede426c0f6939385324b949bec6010c521aac3568533089a4c5463f4247857a091a5e2c299234a2edc164876f213611a437186dd050e09fc5828bc526334df410f4bc5960a2f14978c67b25c92f1698c869691f71444313869291b72c2c55093691246236c36a86cf0aea0a6447d81eb27262edc16487730e1e2f1497884f70b6e3e2429e8b8717264e3c58e52f185322edc164876f21364df43494bc5978a04e49c84bc5975a2f14158816d22164bc40dd48fb8daa1b3c2ba82990d4223ec9c98bb705921dbc3b9909b0e1e457c98c939509ee16dc0f68f890a664e5c9ccd38126294e5e60d8bc1271e2d629cac2990d4223ec5db82c90ede426c3499319a2be180431486ab0d5a14cc221844d263231fa9c9c1f5049e093498fc4f121db01c40a6501382ee0a4a47dc2a10aea2f14158910b0eda1d4c47d81ed1f124e4260ec6010c521ab42268c9491f707d41268139037605ac14948db91b6123c248848b263d236e46d81eb21762c14806853d14e5236e2ba82990d420a8447d84f70a1607b460e86d90ca2196c33d8bb71f124e4416490b70ee64b94387828d0b6e14cc98a859b11b6129260ec1ed05323f5c809938b176e3e241648fa70d221dbc11586010c52426c8768c1ca7232f1460f8b71271f04ec12e8f9691f71a5c30b86950db21b5c47d538b857a4dbe23486e091f713bc15086a1216e0a64300859b094a23ec856910b0886415a491cb0b25ae4dbc5858aa126d23e0449190d70cf207bc9c5538d8d5e48b422190aca717196c32b82bf27054e260fb92e4a70f0a341418e72a70b0b6c1d05383a6c64e061468283043d4df6300862926f94cce999900c8bff07e42ff537d8d561ab429e844d174d4dbe2d38b0a9ceb3d3c7eb8fe1200e3c2c02081611ce9267e4cf89a309494c4e29e8ba4a60732249878bac9247169c49190d70df24c0c2a9856526dd4c0e981817326264dbe23483bb1f024d0c32b82bf0d424dba491c92326fa13140958220a6fb169c49190d70df2053c15f86a10ad2126c29584691f0219e432d935d0a660a649be90a703ee0f4c220844326ff1abc986d30d10314df61508455020a47860d282209247169c491812b23c21be4992c6270441053e32c814ea3c3122c2448491091e123415f86a123c21b7c2338f790ce64c7e313931e9247169c86b86f90d420afc1508f79216e236c992817326f5236e14c89a31246259446d915f214a00da9bdc3550a614de6582915f15c94dde0b982a11036077c76581a9021e023c03781290e02429c24b937583ee00aa981c12b0a22189c98153739246097446d537184ba3f5a9b7c2a1214e42dc0fc84a48bd3079c2f4536d813604129b5d29704454c9e3349326a6d34d34550536788760e5a9b2c4590701) (ReplayFast.packedGroup 6 0xacc583862324421b0479482c9052e29ca794c76f0e963ca453941a5a69a069246dc173054a15740f286c1043206a20d2c16911b6188c81293250349236e15291d4834b0a9422d81050d861bdc90e81a1034a3f5c10d81f511b54c960b49307160d06ee1d481baa60f157437692cca5f70ef498352f79d1602e475d52c983ea3de415d86a525f94b0e73c8220a47318a4110521385424bec10d51d588b6088408281a50d81429e37390d6a0af144c1a45025960e05a431192210dce2c2a0b4c1691611405e299818c924343f414b874b12412f2e2d28bcaa02705ec9bd4f65a6ce1012794c2a308b6041404d85330d664b22651c0d907c91ad635a90ad24a5323e856912299173e049b184f303b531d60f68fd698df18fc8d44c598b2a4e9260ec6e921ad2ede234864a96ef156c35f49af96ea04ec5e449a7866e31c20b4d34d02d1269623489518b2a0e5a491c04b07d1091e9b680c682d305a40fa92e50546086c2668247026601245398105261e116457241698546091c4a8829902d20acc164876f0e96426c5828a730a7a1abc5db89228ed703cc07e41698d4e091c4a8816903de1dac4d286f5184a4dc45bb49a5857e435c2d38f810cf2195c9c14951848e0a8c4d782b312a207d4972821b0c02133414c8133059201243b781052136110c35649238d56248c0c54951934a05a41238a73261e2b942cc8459077a47544d38287051a125c9b9925726c6175c15181050b320ef44d380a7204e0b6400f8951203a022491c49a5877e05a42cc8247134a144c539930f269e2b9422c89a7a3aa044c60e49a5848e0efc0b48599175e4c3c64589a7134a30725e2c3a917670b841b549af82d2091c5e289ab135e2ecc9878c8f0b320ef460e4c1f850e0a347944c1d8546116408280a723aa07dc5e5d21b07351f8624087258fc21c9206bc7fd01a7035c00280d2978b435c3758baf261e322c5acc5972741248e08a8601044124863b782c88e93044c9ba449583ca05cc15f859726724ae2123c247092a0acc9c846c984ba248224ac16903ca091c159817305320b243b7909b092a07d47bc92e51b0a180433a86ad089e4df224ac29905660b243b7909b03ca1b0c0b986a70e921b443648287051e1252364c29925ca4e4c3008f64892b0a8485390b703f21254451858c892b0a849bb85330929091e15082990d4e080412386c9124631d46519309191e427427c8b7692471a840b48f790532248c9ae82c892471a9c0b486c905424c243508f790402091c1e182990ede1dcc84d872125ae1b44491915f18362d6462c825d09f20ed486b8f810cfe4092491c3c3053231bc5b88c1f1912307412e807b089e0ea49ab80c70d5e0bfc1b290168ed71be45e246c982d22c2c35082bf0b2e248c9bb853326ba0a8414c82c90ede426c24ad39d0d5d05a65458169092a442c3b7874b21360a8c9618b04892b05a414c849505660b243b7909b05424c9224ac2a102d2125414c8bcb1946442c3b7909b22be4c246474169892a05a436481f50ed62a2c14c82b305921dbc84d874b03ea0a8c972821b0c0229cc08a86ad02da061c5dbc44326d91dae14c8bcb1766442c987816d0ede323c3a582a326b51b260b481f5092a4b9430082a126120a6436482b305921dbc84d939d0d591b2614c8bcb191e442c2279056837b1a9480941bb85c21dac1b5416995162edc0b4829905921db43a99099092a1a6c0de80ad16162ad45398f0d261e05b457d8ae508ca06ea0decbb705320b243b6875321322c2c539930f02da2b940de83bd069e15d41cb8ab508ca3c3457d41bb8c9615d436481ba8e931bcc5e2416995160a845db849505321a9c885876d0ede1dcc3ad909b0e924c2455a8ae514b2113c12e813b0d5e1ab430092e5044207c408a92f71e5e05a431f9212a68f144c34952f7a6121bcc46d8eef1fae066c9a381051d1a407422a83df06ca31fa95ec0670111125624a92bd272e4bda9b7c65b26dd4e5e0fa82bd0d420a6473a82c90ede1d2c84d82a325ca0a4c300816b0d5a110c082809b160a201c53952f7976e4af424a829905921dbc3a5909b05462c148af92c3170e2f0429e84590d560414300809b25934bdc11052c3853229cc9bc853d258643f295ec6a1259207d415e8e7505420a64164876f21364b94149821b0c02065495e539185420a64164876f21364c969849378a5932edc15084950d4e0804361824705320b243b7909b273a1abc35685330c024b9414681ed262a0f0c2b2939122be4e5a24ac595092943b6313850d0d2d1b460959324892b1b449d18495273639d40fa92e50546086c26682bd05321a9c23486e50cca18cc16484550ee60414390809b259243b29d2c4690dc5125636893a30d4e12529d1c6eb23494e6e05684690c9629cc86ad30f15c91b4636890d4a6b7086c22c9183822a460c08250d5976e0a6416490d527364d6a86acbb70532435416452c381364b0a86aca8b26b61bac3b7874b05460a6423486e3050e4b9410d8627021a04544518a73245a05b486a9124a6b70a643b7874b26b64e86234938b877a4e2a368c6d1160e4e6e37591a88da34e6c37586570ca21b4405684690dc64e1414386eb113e423c89284a51787189c5e146d1a736194432b86eb0c7e2a2c5db829927421db41619373156a0a6416182a104ba23648478469224a))))) (q (q (q (ReplayFast.packedGroup 6 0x4874a478f4f180e13140b489130c2608147eb8689200e055c0b184f91f4e50cc5f5926f17ea0eec80785b11fed08160b4890f1226057c0b081532866401c7d38bf509da06fa08dc2b302d22e34a04876f21361db484c8297165a2444486853d22821abc355811b083e113484686cd0be215dc2bc86fd0fea183a0c1d49103de05a410281830556523c7a78b73022e2eba0c1c29505660b243b7909b03de1a740b48b7103062eba102d49103de05a410282ab2442523c7a78b93163a097c7eb8689200e058c07d8e2e9727045c52c4205852a0acc164876f21361db484c81ef1b0a1a740b48b7103062c745d8825f22be42047eb8ba5174e3e145d48f0d04ce2e4a0c1cd83175a2dd408b8f4f22823a2c77e818320223b9c1028702975b426c29e91410d5608347734b7183de05a45b88bad1942045c98190811e9e325489fcefd227e18f48cd943aa92305a45ee8169167e07bc6258b97022e4504299853d243a313aa47cefd227e1aeaa46c1b71f4d522e14a8297171952260d081eaa90f0a6478a50898af64224572548585321abaa41c04b230d520632983cd0805388e7138e29063e388aa3fc6530cba423aa3ec4551d5551ee2cc85e4a62b157c98a53138cba1022646c0a50209080e304903a83131d2c3818203031132266448c8d176214fc6504c89991214ec9894c8999122eb2960c2a925811d760f982af05861d7411a54798552184c35e547785520a4aa3ac4cb0c7151ce2648568a8e3008c00e80b6a8df196c372546d8cd6474aa35c5fd079e07faa30c259058530866269461184151a60fe824ca8cf07cc10751cd885a4732a11c2b3284551962f683910bc9518e3308694a54f114c953424f83f6093aa30c259180d309615782b31849517e8ea922ca1570c8427390aaa3ab115c8ea50178e96405a8eac5610c3e1ae235fc2bd23a906fe22b86bf0d7a153c2b081bea577115c2ad92baa6df188435c41d3857a4dba057c1d3015d437e26290dea8bb06a4024945b898604d2a2cc2431f013a2e745863d1e9d515e33080ef0811515623291d2a66705cc99985a71035514e8e48f890dc951462758676a89f058c81840b1809a02c2609c4bf0c692f4ea278bd304be304aa27c25b04ba2f72a26c6250949512e0d681a928930124769461185ba0b641f3460d8092086a23ec61108fa18329f2ce8327ca3ac2994c59d2651511e14b818ca88b07d413181a48033006400780aaa8870a9431784530d81510602191caa87f0efca1ec509068950ee228838708760fb2a1cd419008a086a9c6c5a7271950de03881e2a86b1194856535185464d441f64e1d82b63872644c541191150ce1d7809d018d0b0e15782c2830306043555431898612fc110542f84d250b63148f7ca69b11949a6542b80d616640ee5429878e436e17690daa84f13142b5542589e619caa11c7c70d9905e60bc918ca843044408781daa83f0d54755541d9f9e3cf40c28e82a8370a8c0d29344a833086ca028132a82f13242b552fd83ea189c30b92fca2c31a948b054158b3e1694252527980920882880c1df03b213c48834e87854a188c93c4e6f88a24402057c095015d37f66fe8e6f017202f474354138c461b9c910541188b20a8c923540f8be6147c319540d879e1102a05c2cb28130a5c164496192c225940155407a15a11644b241a5a80a069288ec2bd2239501610d84cd043d500e23494018b2a4e2a9ffc3bd072d4fb61a783bd073a162c9f653fd88ae156c36053f1a7e21aba753c3bd1d4d4fee15982c8a7f305b40c353f78cb6093a9fac5130d2d4fce2288380a7e3107c36653ef8c4e185c977505782c23e8270dc3bf20ad385626284bf0bc5381670a8e0502c2386a9f6c3bd073a1644252854b09960e029f5c43d08660fa232fc65f0d291e2e1b2878aa7c345d481153bf89d24efa9edc3cf08093d4e2cd93da9e8f4f847a38f531c514f869f0815d02c63caa9f4c06700d60762849c0eb21254f9e146821503514f9605c8e1ea7c738bc7d381551e9d4f8670381571c254d9e150812926cd4f7e27885a8a7bb3e5c0db8fd0a7b7168492953d989da145a9ebc5070d294f561e686530c2e17fa9e9d08f27a34dec25253338b4e4ccc7c052f7a5ee38ba9e7c0b91d154f3640690991e1939be6ff8e6f017e3ad29e5c42d08620e829e4ccb71ade05946bc4dfd9bfe37f405d8e24a78f18cc10e53c5869e0e829e1c43f07414f066b78d5302b232da9dfc4eb0dc94ef689c918903594eee2328396a77318cc1115339a67238729dbc4651ec94ed66cc8de702c235429d9c16519a14ec6279806f02994ebe28b915709d61b7a9d6c4eb0cdd4eae0338089002202da9d4ccd102b235a20b4c169158d4e9e07a824ea74b180434953a19f6238740af8f3aa73b07d432d824ca6fb02949be539b80da44e29cbcf8923921b7a9c9c1df03b213c49c8c06b220d4df615080a126ea086a9bbc06b02a14dc61ec901ca5d714cc2dd4c1b978204ec60d45598ab24baa9b3c0a5034d409623282bd0cd640929adce0d02ae39629a7c0a908b23b429a6d1cf080943be8e490ef00e2102299cce1102ae3992964c6eb18b12f0e0fa8bc31ef21a8c9644c23a2d6183a4d7c9af18454c9614c86aca3ab19ac37250258b2a1b92794c623142f1bb491041a5942e086a0b4d34d034a05a422d82a5204a) (ReplayFast.packedGroup 6 0x2ab45ddc1f114152ee60438348972b310420a8c2e955b09b43b7909b14972ba453b87c1162506e623485950dca02b424581b9141607c47d5902902ae05747ab80451c69282e52989bd14921de69878a5e83e3097455c41b983e218fc12b80fb04220d240dc448b94d2271c3bc8ac0837309b43b687750eb61e6423b81b914a60eb44de41b983724d6c70c41b98372122c1578234891705540ae8f8683732ab403d89c482fb292c12e8a7e812b165423486e505460c1c04a81f1051a05f42458c8b0b2a11a4a019395020a10c450581b897071f044eb4a01959a271c56089f9a38229a20dcc2fd257a1ba47459395258a18fc05686eb0b2a11a407e806d012e0e8c5008b9103722e0c4fc8a8e970b0abc53f4b83963e09745ca49f9856205b414b9409225a1db421384290e4d06e60dc89f924823a0c5de809d170906e615881b904da0a5c6b68d6b0ed9280637584770f8a1ddc5c18a01150a1de45314b838dd22e444fbc2b12216502453c448b85460c1c04a828d03e2165423486e50dd21bac12b80fb01ee4d540ed9403272a041421784310916282c5c889f713f22a14531930f152127de745863f015a27dc0dc4a0b877e0e5a0dcc2b1163e09b43b681b9172927de1588297072e0e8c8968405191d126e1d68b4689174e54056848b093627dc5dc8b830ef30eb404e924c89372eec4e0448b8c7e4e540828431072e0e8c23b87bb0f8a1d6c3bb826d1416293c15a8f2e82fb1654008800f191602da04ac59508d21b9415186a1216e0c1c37486eb0526302404a80f70ef205f45ac80b5230e041421780cf0056128424b925f0ce505f6245849b02f91de637586e90546165423486e51812095c3508293039e02540079411016e1de41d185db1d163a240248105085e10145658c8f08ea3c563e2877704d93a2674582230c023a247118b1e9d13095c7448e2316853a2613682970ede426c7444e8b8892111c2228c829d131ab45894c8f88be2bfa3bcc59508d21b9415186e90dd6323c02482230ef217cc31984bf2365323e151859508d2041461cc431072d2f4e2078c408fc33c6c7708ffd01921f8406843078546165423486a103ea0af414990b70dca19943348c8f268a11548568307187206f45e94c39987211a43508455215a0a8c15e81f50b2a1b9485b843b06aa4c9c3189350860f07d41498091216e4544131824b0c1a01b41834c8f8b2a11a415e86e50dd21bac744448b82fa122c6474e8983ea0a8c1318c08991f04cc9dc4c398b2a306e23483a0981f10ec1d04c09843e17cc5fad40526312f4e151934508aa065485682230c6212925ddc26d1c4e3a243ba80bf176b1e6423b4b9987660eb462e43fb88be0fea5c8c6eb21922e6450e8bbb238230e2505cbb5182e282c60791c11721185630a944c963b114c9b749a3a59611a44d1854f224926be1598b0a934706fca2f827f0dc118f691090a92439046e0b4811a82971df47c486dc8237046c31e82bd1dfa0afc0f68b1d023618f415f82bd2596052c23481ed0d42268c22d92210c2642b430f89af0cfa1a2436e859b094a043471188d8935f268c910861f023611a4350845b215a184c90e92cb135e154444f84a4935f046c31e82bd1dfa0afc0f692cb02963e5c4d1921d2442187c234845b0c2609fc52c8e8b1f9a19ec94186dd22824aa490a49a382362c1431e82bf03da0af4965814b0d86268c5e9931114b23e9c07d89af183638bc1d7815d1fee42741e1829d27312f4e4d1811b0c7a0afc0f68a591f4e03ec71793e302ba380c80349a3823618f415e8efd057e31d231eca5918122f4c08d86a10c7a0a9c85b90d708d207b49cb86e30dc215d42cd85a1191e2c147eb89a304d64c4491686830cfa388c26783ef16122ad456382991e2a2fd2604ca590236435c23481ed0dc24474604823f1fae2eb4550463d83de4b0452c8bd30236435c23493970dc23f5c13586831c4618f40978011001e011405b92f6a60703ac0a18250a583046c234911d160d1a3e25e84c50d1d4afe1bd8ff6991f116c6475165941e45943cf52a588aa49628a8c1cf04852ea6a388ba909494506350947108d24b2c36e90ad257d422660292a49dfb2f4c59a8b2d04b22cfa63fc45507d1268ea0389a91346521c49a4bf5978230dc5fa820f18fd3a2e0ab815d1e7a387c0228ed3026a132435d4c099f4e3a2c7eb80fb27c638bc604815d200d3a2e0a9815b1e9e30248034e2381f63d1a6c1c135003612340ff4c9580f6388a604c4c3275d3016010801b016d2ebe856933b08812eb612f8c4c975345dc01280b6974b158c30f86ba96e3045c79e4b1d84d63f5a486c5fb03fd1f1e22983e68d5710bc8d5457984523e9a2bbc7c71e19083e14c8259210242948a842058c52087a08dcb0b02d22a8408d82a7040a1a7c960845b2442487430085330aee2b1c159829505921dbc3b987570e421c3c5828579156a07cc107457985660a5416487730e1e1c843b7875702e614cc15382bb052607c4107c29514b22b9412f83af041e16ea123c0fb068d083e1078163048d15de0f68b05158e0acc14a82c90ede1dcc3ca870f2112400c0828ee71782026c1d7836b21ea16ea102c11b16120a7456382b305921dbc84d931126f1060e22a82a71919046e0b49491056607bc0c18c05165a2e34a0487730e42046c60482ab2442)) (q (ReplayFast.packedGroup 6 0x1db43b7877321321d2c39080c11936423453b8297030e511c25a80330a861f643ef914704a647e404081551f35326e64e840f19351f2e7a28f9f1fca389c8008f1b02aa1f2a7abc3bf069201841df8c390b9e142470790130de63cde00a80171e6b0a94799d2530d8130e62168c389e5b118496a4ec380263b0a556c0a50252013c909868715593c6603086f29dc3115c1c04ec788b615742ad918702093b0e0268e9b01e53ae61518749043d1d6637986750eb13ace15784209d5f0e945194e9d94e22c042a08ae28e3b132438e4e9983ee3b1a70cc48924c5384e22484471469383e008800f016d383684d93249c131e841f04e05a4fa0c0a6ffc4c72679350e56581f114b9323e02292bc842f085c997484b8d4207d44254c3b9e660a840f34c1b9836323c61d815702c63812647cc1b02ca056c7024c3b9c1205747964c1b983630ec0a9815f1c0930ee7d681551c6d306e7ac8f3702b2383a4f0c3b3074a27825e9cbd31836055c0b18e18983738340ae8f3497a73e1c72c81551f792ab6150804b2691248e4918f971f4205947094923924638a40ad8e1e924705740ac8fcc8c3b03ec110458197a6311a2acc4a528422ea21abc4c904410c1e78c8f9d1c4a3f8c00181551d8502560b9855928424f4a030c595060e17841cd82a300c24d1418385e1280602540f2861d15590256151934508aa16542348095073a10ec1ab892301550256151934508aa165404a85808e4b11242238aea860f165418380610e4a0efc60d843b0fc12eee22493249723028415190b704f606549be47e188aa0a8c9a2918507d218c4401430788d21a840308455215a0a8c9a283070b2a1f845dd8eab088216041e583bd1876060c55682bf172130ee1e591bf00321daa5ddc2a3268a11a43508455215a02540c18aad057e4da45c8d0b724352ab671a91888fc30a8c0309345015a026c22a83070dd6095c07d87e1261218741d183bf0baa176c9a091b5155a2b2c1368f470ee642c44f54aada1ee08641f7461d85464c240c180fb08aa16542348581212a10ec8c283e90c62187417f83490b9e14249a08ba88fc31ba43758595012a16041de85db230e4e540248f8126aa1f845654a018892111c61d47e19e8e27ac5be8b5d261e2c7a2c0c469072d025621d834f29060fa2030c595012a01842b2c5e1073509ee15181aba16e4dd414941978eee4c2a030c5650dd211a42ca80950c963a2c9c286eb04f6018439283bf0baa2e54151819708d22c4c79786e518120a340fc937b035204ac25286671ad9018604a859504f643742b286e908d2192c18386eb04ae03dc07d839b07460efc2ed8b951d162ba4589829904da1dbc3b987750f2a426c39087991ada4c94357847521de10940d58061177a160405c83651c4116061b480c7065a0f6456940619d3a3abc74c8eb31bfe4ab475c80611a8509ee2348595012a192c18382a30b023e040ee84f304f6441a2c0c6e908d2165404a864b060e1bac2c087e10baa2e445748b13177629dc2a08fce8fc3192c151839d08620d5c0828a010155160637484690b2a192c3758257155a2e422b2c0950b2a323c86e817f08d2192c18386eb0d8616ac10085650e4a0efc2ea85db1f963b847fe8ffb1ff2148c25484d50b021f8c3ed87fd0e6a1514069913d1e8a0c247ed82e115b51c962ca839a8acb165436185ab01ee03ec2b285d50bb61c922b2c6c30aca03ec7708e2700621f82647c4690b2a025432582a30dd21bac64782bf1f0207740ef828d181247dc13dc3a1003209ea647cc8f0746025418384770f8a1ddc37484690b2a192c3758b91177609b2392cf1b1dc2389c7fe8ffb1ff2032401884d50a4603443928580991f165404a839a9403183493c91bb098a12fc2f347e181ee3adc7cf87e1036e3ff20cbc10d0226280204ac095032e1b4e2af83bd269d10368dd8220832f10340cb809503ca178464786d29e5f0a1c15692e51d131804741c299261a4c92647c6eb191e35b2206c095032e079418391b50bc210344e38ac115022aac52783ad02763ee2206c3070dd23a2c04a819703ca1784375840d0eea1e64239845f15fe323c369c6d31c6b01b403380fc991f17842ca846901ee3d92369c59508d2025a0cbc095060e065c15f9332832f1ba404a80ad060e0a8c37584690d42065c1d183bf0baa176c9de806d00ce01bc6478b9501fa095c13687730e4235b420484050da610bc9988105032a026c71180c31379323e23b87bf0f8a1c843bb840d138e293c55f807b0189103613681f102fa442c52f4197991e065c36986eb0b2a11a41cb8097087601b42068d6d95fe103c57a4d6b84da2b2a647c6eb15d227541d68fec970b3fd47128f9d103a3f220cbc3070dd6065c565821185622e120cbc4690b2a1bac37482a3060e025437283970876025c0368431020a065c1468067258a1a8407e82572662084456585330b9e49747118b7c94970eb492641978dca1a841498c09032e06542f38223080a4efc8d84a01894612449e34095812a0afc15682a30dd21bac2ca846928064e540828c3907460efc525847714021f143bb940914ed292e5ca8a7714964294a044a0194022a025dec557139906e67fc8e2706463f9204ac59508d20a8c35090b7060e1ba437580950bba17849a181e716b207040e2829303ee486c0dc8bb9172a) (q (ReplayFast.packedGroup 6 0x423251bcc95082a104c51b4b999d16126c75a8fef1fe238947ce823d066e12a402982b7027d277e7f68ff91c4e3adc19a80bd13bd2c7e0fc92ee94172dfc58f88c788c20acc14b912c906b3fe47e58e271fb605941978b508fbf0a9435a86c08ed71184159912c8bd707747fe8e271fb63fe475b8f9f065e06dc0ae8b20872b3c5423b438f8042004c05540af906a23341d98394805b0e3c01685cb015e16fc15085990bd64ef21cac8c7012a238a1c9c10d1e350e3e05782a1005a0e542c58591072616642df806128e209a41c786f28eb3116c36040af8eb202bc01685990b7e01843b5838a8eb302bc01685cb072617242e185bf0eb21bb41a48bbd03ae248c5054759805a0e542c58591072616642df80610de60a94a38838f8eb2116c16e8f32815f00b405785990b7e018413481a30de5085e7a382171af232dc0ae8d52812b0acc11e402d805a02541c78b99071e1f7c016438f805a0e3c0608f18945b10e421f8396871f02540168061071e0ef42ea838b0c5228b42ab4aad8892111c5af438f812a00b41c78aad173302d40598629230a08841f783cb22052ab6016838f0fbf02543b5c62901fa0a8c426939f21110e3e04a802d00c21dac1c785e70aae1bcc317855b14591dae030802d0b9e0e2a3a3c28d03ea4d8a2abc2a326890e3e2eb838ba8861bca04ac02d00c209a404a86f281970cbc82240c18aba510a04ac2a3268a510c3178ec700960fba016c0cb005a0a840608269012a17841c785d50bb60e2c2f591390aae04340d445eb80da03f22abc269155a0a8498486d105f644e49de81ad020217ac2ab90ac8bd703f4059921b1d72278c8988557a79217aa04ac0cb04d200b404a81e50aae38d461d45578542066c515448b94be00dc55d4095818200b415080cb261209a436882fb012a122c10d8e3501fa0a1c146828f03ea07dc0d380f3020250d45c84095819609a40168095004a007c0149343016e10e42328f790ed5025601680cb054202542f392971455025613482a10a0e1a142e7821f1c6a0a1c0fc80952779122e052804e84272f4c24d8fec819700b415080c100c21bcc2ae80cb069e0ef422b93fd1dc20e14316804b0601064e2308474819700b406581e500c21bcc2ae82a108b604140c9918900da03f40d1c2630582084a065c02d05420184379845b020a029404d80c10aba1b042a1862d0cea02b40d180fd043638d408693bd1ef2122c2f3838f071642b43ac80cb2435122e2ed851b092e2f2c4f1848a834700b415080610de6116c082809b01821574360862d015a16ac13180f704321d1c2f383a30aae068a3a3c5db10221024245c7df172a1d1c5cc848a82530a8409493570a86086a0e0c1c1209e0c5c8314f1b822206a2757c1c11c82075618a8e4883830c8c197903e83473d14713924d1ff2068c7f2402d818200b413481d50bae17840e08e99869e2ef65de82a308b2493c11041c1805a1bb40ea85dd0bc209a475782a303ce282c0e481c1038a306c10a81a521c9075601686ed018201840ea83bd0bb63a2c1348e7381fa282c4918f430d26180473989d913ae061c4e34e73992a2b445358abf261e2b72505ca0b149d17ae6b98cb71af24ad46b841d5805a17ac0ea4e0185324fea2f5c2a308b2041404782691c6a46241518459020a50442f59445050e0a343a4849726c5075601680c11c021bb42e782a31d3202d41518e1904d2080475786170c4e19e42b886a5093a2e1488381d503ea39ca5c2cb851246126a757c2a3145a28aa74cd3951455380601682690bce141c286868525ca0a1c14681f503f24dec9c18ba8977b3a549b24a2da4f2461a515cc390209278e1e78e988d6f0ac4a0441f1852e4fea016c061018200b437983bd145500b6060802d074602b403086f3054a116c082809b288a07c42abcb95177a122e70080c283e311dc3e287770f7e1c8406181f113790c1e2238445145907c624581f104d900b606080ad1e3200b418385d70bba079c0e481c1038a0a9434f845b020a0a4c360809b288a085460d849b0d6e2e5470080c30aae278a700c7210ee6326e6a1826c8d6f49344de4307805a3c64152845b020a0694a229187272a0a1c146927903b64d8c35984ed0bcd00b678c802d0bae079c0e481c104270a9434f845b0526084c360402d9e32030401685e70d6e1acc18380f7054a3b1c0828e0f26d60a1c14681db26aa31762048d6c860f030478c802d0bce1adc15280ad18b900b62e78c9b01ee0a9422d81050d82461c31691bd043200b440884ed08121d1c5cc8306993702b4152845b18bb041404d87df8fbe3fb24f0c32d00f9126e4f0849b13bd2e0e5c189be949743dc17d84cb044128ae152845727fa156c9274995897e130c10e47df8fbe292c1d98c5c8fbf3abc51547cb8892111462145598c92311a0c3c2b31d05030670d80c11eae0184379855d077e0a8461c86c10c5a4d3c0c3454385424f9a290c447088a256a0c3c3030685033e0fb80f281830efc1a4850f0a12173c2ee8f57077e01842d58ead054630e418786f30cea1a9c360861b020a026c8c38359069e495c1cb93bb086a1174a2280c101fa50648448113183d03069a9866d0546095c10980f7019e03043a387ca81834d4c33680c10582486c3e58981081e2652060ce010cda02b4149855902d614843e5858104da) (ReplayFast.packedGroup 6 0x2afc31f8bed17e62dec5f44bed8a22196c330867b09822afc31f8adf05660fbc5bd8c5f17bf11343048e8293f7407481a8f610a7614f402089fa97ab2cbc8164b7b8566118c8eb8e00966f4e447df42038cf61a0c261822104052cbe9b8903a840719ec26083ef0a1a080c5978bdf0cfe1a0c28884c117f22cdc5bd937120592dee5fc8bed04ba2f543308c010822414c5b6c3df1df52cde286851104062fb45978bdf0cfe19ec628825d17aa198464c8c00840719fc33d86830a22143425e84c1243a2dec59b8b4f185a097c1f7820318c52cde5b68b36982b40741048f68981713042618dff1f1d2db6260867b07dd2cde33f867b0a1a12f490e8b7b18162d045b3860916da2cdc12c8c5096db198464c8b6c981719fc33d86830a1a12f490e8b7b181630fc3048c4b04b630543308c45193310448434c4ba05a10546254c0b8cfe1a0c261825f1816314633f867b0d0640ea605cf61041a3bba5bdc4c10a1a144433d8b7b18160fbc64c4c0b98ee10546504b7b8cfe19ec341850d18a22dec261902d04be08846054eeb87be3baa774c31320423ba41ec820d17f92e2e1b2818517153b0e7618e449e3339141898e4e94533c6451483a514613c661d983ad18b5383670690909d8f43cc1754c3b88c230ea74cc04107b2082474c4ec39ed2057c80e4e99a2a60baa510c3b1076e2882739c00320f608248134e3387b24302713d02d1f1e057c7304e25a18e0baa706d08307b24162702d16b08f937fe7bb83131ed132562308299056611d43dd87bd0f8a426484d8777211a1ab4163863f0c02095c3494c5d83ea098c10f4c1f83f2505460f4c29853214f47e19408984f188c64a49a38dce268a607cbb50ee92f4e2858340974b153c1a8462b8ac218ac3604b9984ca4e725c8c16325652e16314930096d71a1c94d4b1f8066499a51bc2a917492136151884c941700f49554179816605e22cfc59f202509f60ae827c93bf116c970494f8536442246dc44921b120d62078ae08fc3198420147df88c22f4c23946b59c820c9c72c4631853e1ab22f5c46114c1162e9368e050695150e33b8692871f2aac7868ace848b06e44a7840f1295077613492388373104c20a8978834738940aa8f9c829b118422f8b02825310e41cc40cf89960c0a057c46113b100b605785db0bc2068c0dc82a10baa0e4c2e483bf077a0e8c016806102524f2c1c581050fc2292c1c786ed0da23a2c2a1814d03ba05cc0ef80cf0c0209145b18a3715ba3cbc613840f1851091678d84770f7a293c7068a5e829b03f4122814d1c4d150e1c58465270a3b1a0a6cf1916c601c49e4814d092e2e421c7ca4b0542041405080fd02520e4c3798675192a150c9c78293048a07747bc8071220e125c01589e31ada20d2122c2c101de091478c41b9815e17840d185db0b920efc1d1802d00c2095c07b826904c61bcc060838b03720dce2328404837335b423b87c50eee06e2057c02d015e172c1cd4213854204340dbc113043502be0db81a3054200b4030930904260e6c2ba85bf0b3216442c58393069244dc8e781050bd60dcc3768e8b071e007c057814d12450e3e150839327de2c7a1b9c2010de619d464a8f350d6a007c232814d231e2e12109c1a305424c24030826904c61bcc33a80c10aba116c64a88db0726179c10c85910b160d247c487df042611947118b62836f00b42e1839a8347068c0168061036e03f41b983bd077e17242ea94430de618a49cf82a327960e2c1f583e90c620bfc0078ec2871710d46074373834606dca1681b700c200b41b985bf07150dce8e68e6d07d618a431786f2836f068c0168061141606dc2ba85bf0b9216642c885cb071e1bb407e83491d320dcc07680ef21c2248c4ef8b9916d50dce151913706e50e3e0db8a0b034601842c585910b9216fc15186f308b6325479b81050c5a186c1a48e990156008c01292ee836f282c0d1806118ba38cc1de85e1036e1bb47458e7286e7041400c8dfe836f068c62e8e33077a17542f08a0b005a01840db40cf81fa087c03881f5019d06de52582a30de603f422d8c95020a186c00c838f1e6603cc23283a108760dcc2018049224e306c0ee8d43036d3cce15194449c6700b41cd4dff871e51140794c81888e11146404c5d94160efc1a44b959602103c57b4a0b8b8600b42ed839a883b044c20e45eb87d60fa4318804b05fd15961bf8dfe883b0a340fc93d0834709a40d1439d9e86100a0d1c1a3005a018437994430c5e17542df91851d6a10d41ce41a38aca16642df80610de60a9422d8105083a068a2b2c02d0aca00b4030839b077a0efc2ea85db07360e8c37982a501ee116c1318c95020a086492480190bd6282c8fb8c5c94172e547118a0a8bd7095c23b87c50eee17ac8fb84090371282e5058447088a2d5a58fc2a107263c3c10f812b163d38c671883151c653b5e80d8317203d3ade8d791dd1dad389e78d8ff91fb6389c75b8fe500a627a278dcff91c4e05947e54f1992462d8c2f54ec7a7aa100c32e817696c72d8c5a4840f16952d8e20a841316c52dae5aa841516d506de7588fd11f2e49040db4eb98c4e3ae20dbc1b716413ae609584d082ef12940bb93d28ab307040eace4103aa39620dcc671037240041368c0d0ab230ca75ac43b08620faa64ac2a50d8130ee969847497a73d8c3dd4bbd88c2)))) (q (q (ReplayFast.packedGroup 6 0x1a0c275867f205a0464045809f1c76408c18c90271d4a3f5a04fc4eb0666049a045c6830cfe022c71d809f01ea3c8204fc67f0d0604640458e3b2046016c816867b20760cf404f82d909d614641f2806b05d50f9663484e709be3ec481c810f27224c1474b42eb9f62139c6344127a04e3c047eb408b8d060f94341867f20461a0c33d867f207640b4045809f87ba3bba045c67f0d063d0c7d8808b1ee61fd2045c1190d0619ec33f903b00b613ac74f808b0f2245d2045c0590e36022c75e8fd71e02409c05e809f1d1a049c01992888407066c73c409f817a00bc7af808d02aa3d8473c917f02fe40d41b1809e811701b438d82d9040605547eb8f611e02043473c804d22fe409c0bf819b026a40d4746820109620d8c05f802f0c1e027c2f7808b094a167c05b420380b2080a171c3f50831080e9118eee824f3d8408ec19b26b1046633f8683203a40b433d903b024e38ec971878121d604645979023083238ec971877b228e0472093c1190cfe19ec341902d165e407481d805b09d63f5c0938ea5204d049e25b812720460fd47908f431f624f843c490cf144a3bba093c419096e1eac86782e323b20d7c1b08041206a3a3494b8f608243139c8b6411d87ea3c847a191751f610466341867f203a40b402d84eb061e0c948138ea31fad016e341867f0982047408c847d090a0bac08c810900b6047410184c10a1a130c253867b09d619fc6ff81ed03de06cc0bf8121062601048a1812720d90486821905d04120484399873721461d8c3aa82610a5e3eca301d04d06264182297c22727211216305811885d7046408e84c1097a19fc297811900b6047410184c10986129c341867b0cfe37fc7f083130082408c8368587024f0bac1ec87390a763b1a08cc1190cfe419208cc67f0d0640b433f867b210e19fc261850d00b6042427584c120a6046439990a320063e3c02081ed0366067c3aa8227166d046633f867b0d06130c260805b20a604647c780411fae161c7ff41198cfe130c28684c100b6414c0f7817f22863e3a084c4c10cfe0424829867f0212398433f811d02120c5c832410980b6047410184c1097a130c25386830cf619fc0848119024e39ac7088e3b05d701041ec82091c0a161a093c67f0982047408c8e4482130424734832d20b10426084811986420cb482141098a7a14ec7088e6b1c8a0f648a180411c49016e08e84c109861a0c33f805b1d86389c1968f1880b719fc33d84bd0982046402d905305a2121410184c3094e3e3c84390830212054c02082090a7614d429e90031f7e049c7ba87330e72421487982eb20ca180c26f86fc80b7121408c82030982130c28884a70d0619ec33f860b0a7a1c1c82e8f69182a054c7f08fb323c651047ba8f431d7e3a3c82d8f2300b600e409390430e660fd426f914706191c1e08c82030c1614f429d8485023a19ec33f8313094e302c74c906c8c17047426084bd0cfe14be82c831320d5121608e867f0d0640b4260847da03a0c4c8114119890a0474341867f023211f42978e3b00f6287a297c47d0232121408e84c30d0619fc71387fb189d11f624281190e0e0474260867b0a5e0fbc23e8c4317c6104412d8c490cc2305a297c50d0c1607bc24281190e0e130c33d84eb0cfe3e3c8438ddd02a608247df8be300d614ba3fdc4150826310c62481dd0cc22f8c12d8c168e0f047426086830cf61c1c3fd89fb1dd640aa4fdc31307b240823fdd019082a313a305c6830cfe3f5c08c8485023a130425e84c30d0619ec33f90030c162e6c7878be304b6305c3308c4908221c1e1f78c428c17130c260811d0cfe121408c900308fa2f8c08b8f3f06263d0208cc67f0cf61a0c260848502322f5412f825d023a1304341867b0cfe50c45eb8661180610448298b6d210d11f626186830cf6088208cc67f0cf61a0c08e84850232130426184a708fa130c2608dff28620fbc5fe825f1dd240722a3c041024d11f67c79053210e40b4020820908fa45ac09341198a1a130c33f817f0a8e182c0f7811d0406130425e8511094e1a0c33d81191ff63f7c1898fe68233046408b853f030a1fec920815f1c4238b4175870708f91fee5c482eb13f61e047ff87fb08f92e267e28e8502a6010c8e58f9893f70c4c17587810ff611f47f4460b83de3d3a2a3c4c10a1a19ec33f8547200640441ec8fe08a8f05fc0f74485897a19fc90e411d897a144433f89fb023a4874618411d93f6080c26084bd0a2219ec33f811d16a62c7451b91d516922c6c5e68b46823b19fc33d86830a22130c25e84c1040627ec5c4825f1ec219fc33d8683094e1444261850d097a130410189fb1712121412f902d023a1304341867b0cfe40ec719901c890b097c816903b203a40d47b08b2f0082045c174877f0f021f743fd860b090a151c1ac83ab078639ca5c4c22117e22c7451b91d517ce2e245f28bcd8a7e38324fdc203098212f42618511094e1a0c33d867f04422afc5f68bf3164e27ec12e8bcc97e72fb433f86830a22130c25e84c104062afc5f98b3104b2407481a8f610a7614f494f4bf397da080c33f84eb0cf61a0c28884c3097a130455f84a704be3f5c80e903b206a3d8416886050a7614d40848f0b0ef6451c37e8c0117e63ec2600d35323923af481181c7010640e25f9c4e720452fb632d86610cf61a0c28884c30442) (ReplayFast.packedGroup 6 0x177c08e83c28ff72cdc3fd8b6d917a32da3fdcb370ff6332259bc4c3087e10e419f89fd191e0e823fdc4c3087210cc21e8cbb09662cdc3fd8ccd16da145c27583e7198a100c6678c4387b20fcc6494b6d98862db46674c43999a32ec261809f0d4a1a8c21c8433087a043431f83e7198a100c1ec83f318be25e45d7c50b09491fee65d84c3013e1a8c34f8caf27d63314319867b199e0fcc733409f861e027c3fd90f70ec527f62748e7e823b0e0421f8433117a04741c347fb813e0c3c3fd8e950ec50e0621f843307064a5c1c048c3988632f46d883331b651fee3fd830f13fa1474461935903362ebc782809f1ae6310e6218cbf06323312621c31d064237025d7c7fb061e27f428e88c3252e027c21f84330702176c5d748c3887e10cc4618e79070617441c349fd813e27f4058876293fb10cc21e92ce91870a4421f82850866157c1c285df03591fee3fd809f198e36d419087f68ff7027c18ac31506461fea18ac8c3197908a68ac8cbf064636c204fc045013e516c05882290e7a36d2114c09f01620114a2d8229062a312a114c73d1b45027e6248067087210fc04f83988283305c87b409f9892019c21c801f0d4a10fc351810d013e05046da84c3192a12920a0cc4900d234a40358d5905160a3c4fe825702b608a41258a4c813f3124100806900d6050418f89fd1aba34ac114815b013d27f61878433087a1cf43b08e950e8344841f541419892019c034806b00a2314464c8d5f1a5a32840d98c4309ce08a40a08741044a373c4fe8d12994332842e681ec994310e49e14c999892019c187843f0872130c94a4c519892019c21c843f18a235e464ac4e907413146624801f0d4a1a8c086871b094a130c6d18c4b8626373a624c045061e0222622c331063236d2364cdb31b9e0c6c3644c4381f6363a60bc43f086645fc1018384982b148c2d685449673369445e8d70845708ac59c4c0b8bc233422e4c5c91b7d300e01a816698030fcc8a44bf388923252124c6a30d4213cc124867697e31a8c35084f30cd92fb618a8dec97cb3dcc6b94be384a608ea5ebc6811bcd2f5602b92051a252f3635186a10cda19bc1f8822717112ebe3fa8dbe9737176c6df4b89a40e04825b6c67f19a12cde2ed8cd0965f01240cd9186917b176445e4a4789523e0a518c02f006233524fdc4d30b5622f46c891df23c924ce35286a10b5206cc8e348d986ca452a462c5e10de122f6352869f1179230e18f8cc491831a9434f85ab0b5a332445ec19d282d13f625485ad09f91fee19b8db28fef373c1918cc48feb36b418b8cd08fd319246cb8d67045234d23b1c763198a36cc18b8da08ec71d8c65d83211b391d8e189832d19791d563aa8da1064e37023b0cd8d063e36223afc3311aed1d5619583311b3d1cf639e8315063e368239ecdb30656367239cc0f51a591cde6c480651aa91cce6ad80651b611c6e35286a3021a0b6426784a48e0f136426d8d588d9337449348dc08c9b12b42558da88c170eac29d88da8c07180c52385411461180e29f853d146917be2568315233d17161ec84b70c1d14be1f984e30c99121626d8500890713a42e1851888fb19ec8cb43e58af608f21b8c29f0a7a236a1a8c34f21f50bae10c944884c331a41fa84830832183c3fb87aa80ef01dc1a88e4e813f1cf4900400d8cfe003404f804709d6067c7808e2f1fd60c84801419f833e0984832831d20e50986190833320c1067e7308e570632393a093d3a102b2054c708409f8cfe049c04f906120860c94832412780b613ac18785190bbe19fc80181271fd5003602d84eb061e146433f800d033e0bac2ef82611fc20cb48014351a0860cb4832426180b613ac28c85df04c10bae1758e451cc20c9472b42eb85d60ccc196904c85d7414c1949072833f19fc275805b001a067c832830f00b619fc275800d033e0bac199835100b60bfc27585190cfe0ef47fb435189d619fc780906085d719fc72742618cfe38ba0cfc30f0a3201dc17f819f06320c8472b8f011c5d067e730831d077a41ca03bc0771cc20c5c829407786260c84722400d80b613ac33f800d00ee027c7529003024f0c4c7f0409f813e414c1889072813f0c643014077801a016c275867f2086419419286031d4a3faa01cc8d90d9224ca006c30f00ee049c02d82ff060213ac28c808b0cf619fc8e588d5257a3edc760906d1d2201440348f25045200343d68f770072054c0cf400d811608a4085867f1d22114402d867b09d6157c00681531eee3faca2d8f01013d0036836800d026a3ddc01c819e801b0f5410082a118ba3bcc46180c90019049e1878f0500b60c0433d92bd239e461208cc8c1118a096445e40e182a63e9a03bc30f00b6022c341867b0cfe049c7828261063241ec08c80770006080c7fb40779e0a03848e588d500d23c9c7c583f500ed098602d8f050cfe400c3f492bd0735049e187805b05fe0c0422884eb0a3219fc093826105d6174c76842eb8cfe049c80142619d4a400a093c30f00b60bfc18084eb0a321a0c33d867f063203d48e588d5003a049c93485c506e211447bd90a1086a10f41e48baf06a20a34144824b0dc619da093c4511fee174c7da40e182a6472c7dd407780c6373413087610ebe1cd485180770dfe03847dd80051d8a161c0014119840204d4739409f870a10ec967408b80b6)) (q (ReplayFast.packedGroup 6 0x1bf42f88d8080f3325426c800100f237ac42d8cc880f3325421e843307ce00a4000834709b20024072807908f60984666447b813e10fc219869f07b2319c23d853d0a762e7c6248c5488f70f64958847a80f3325421e843307ce00a41a3809f19de01e46658ccd11820f6423dcc0b18c501e621e843307ce136404f80791d6e37c203cc4d9013e4ac41ec85ab0b5a31945f68df50d0201e2072d3c9197222f40ae85391aaa03946ca92b10b5616b45f68d9281cb027c21f8433099a1c249f58d09070e039466e400989b200a464a8001068e027c21f843304ae05940ad93c9197632d45b688bd0012133438493eb195e0e1c65580e587b60d9462a40099976095c1a38433087a0f9c66683d918d231946588f430d25000664a8029013e011400084cd224204cc04180e5095a0024684815b1a0a341c45e8f750336345468b8cd5235e00ec3c540e5813e00a464a80012242020c26c8d871672056c6ab8d711eea369c8d787d1228e11fc6938f43180236aa004c09f0052325402280011da6080404187b70ef6451c3c0872923fa002491740839b46344c1ed80f51a5a0fd4634847b1ccd00161f9873b0e09000664a8029013e00046d18de30e7212dc1fa8e671a25000664a809f09b219340008da9000a11fc69980f9000232543268da9000a36540ad8d651afe22f47ba8deb010637c2002c09f0f12433c5128d188003325421e843307ce10e4002800101ca03641fa84050a5e2584340809f09b232544ba847e8a5f325404f84d908fe1e3c3ea843d0872036420286a305161a84147824b0cee13bc297815b1b2635bc8d788bd1b2114be6ab83d918d1039600280e501ea34840ad8d2481cb325404f852f01f234840328d0123161eda000c0050c9a325404f80e500020f646d58d2701f2312a000c00501ca325401487b50fb60004297c0f91a4d00061f9809f0a5e1eac3d490cf228e476400091fa8fb703e469a47b5887210f4201843307ce1a4c3fd8c9302b60fcc6b3452f813e1062072c439192a10f4201864d09b210cc1f38029013e0fd423f878d0f1e1ed43ea84fb0b5603941ec8c93191e1a32072cdab1aae17c4119852e800b325426c80050fb6027c6344005992a1934002809f01ca03e469a8d2707b2310e1f990e90e09258664987db87b206c61ee8d0a81cb10e464a843d08660f9c3268005080600a404f86930fb622f47ba81b112c21e3c3ea91af01c91fee21c843d0806365c6218d868fb71fec6c041b1805232543498439087a100c21983e7117a3dd44b0808301cb37cc6218da681071934022809f050a0a3c8d785ad0106148c3e987db043e04d4097848902fe066c0d8854519a60d9467c400589b2325404f84f31e86001423f8d231eea06c4698808319e500162799391044e325426c809f0f121e343c790cf044a1f5427d8d2900c634ac59c91d9000a0392695c4d90b5a31a41ec8da71eea35c2694cf431a52348c2d68f751a6103961fa80e49a53348c45e8d2e99df17345f64ceba28e1a9435188cd094a13cc8ba8d5699431a8c35084f3047e19ba4bac789219e25d24c2c98509fd32665a98b490c122c9a64acc951aee17846ee4c959bba323e34f86a10de9314612681592289312e6ab8d8700ca1392624c19b070d2fb635286a1038e4f7a5b6cb6d19912cde07c8cd0930b33440ae8d6892eb37e46d68bed1a3914e66c88165199109860ae8d6480532cdc261802904c214e404687fb887a10cc1f384390c7e100c6b88d77188635fa29cc439087a18fc20184c30d4a1a8c086850b094a005ca2d925b1ae235dc1f9897907b6341a130c029166e1fec261809f0d4a1a8c08685390a16129400b945b24b635c410080751b0219ec34182611e8635dc6bf93c124e509866bb8d7f1a4612dc1ec82608a7300a46b8843d0866130c04683e700521a94351810d1b0213ac2528d771afe0f644c24029898622f42ef80290a2e13ac046853912c310f421983e70872100c6f58da51ba2310c02e4539898602343fd88bd0bbe455c28b84eb00f2134c9ec82d30a4614e46d48da11aae36ac258810b23f217c47b645398bbe1a7c35085390de2377229cc4c30bbe145c269885b0a71256e0ac917890b74a3497145398d3e1a843778df8811b1a8c34f93eb0c6501e604f8da71ba637a46f984b323f21e248678a251a2d00a608e85df117a2cdc3fd84c3013e1a94351869f021a142c2529177002e04cca2d819b24b601e429c8029011a216c447869f0a762384134895b19d633748dc815919b1256e1b280b91b4e0e4467c485b90b614ec422408d8d4a1a846f48ce923720e442d48d6119fa06cc273808d0172476a29cc69f0d4225d44dd898d0a7636946e883db1a2901e621f8439086610f44b480790806264c29c83f31ba236841b28ce48a7336ac02e836519dd01e6134828f25e100a626f857500b215ec8b98789219e00a433f867b1b5a37749068df8805310e421e84030bbe10fc21c869f0d420e848f18029130e265c4d4840f0dea3772014c029002e00946248c4b0a7214ec4af884512c2256c207807922963682625cd611bde05643458d90989331444684b378ff6312459b8c4a98a314ec8e38d609897130c4fe8075013e0a4414586a11896147488b81db16424f043458d8496432d545a7857b1641312e2ed8d849893130c4fe8d7d166f) (q (ReplayFast.packedGroup 6 0x10fc21c8ce705c701240cd91870731017e2d5847f00f2000404f843f08720b8c1dc81b100be377c6af84b30ae31cac01d405f887210fc000847f036201e402f91a3219e1f4c03c84ad09b2000404f8cff011a26121dcc5ab013e172c1dc8d7885c711fc2df82e287731364256928485c700041c0847b1b0902ee000808d196d017e02f80bb07710396352869f28e501e600083810d4a1a7c1718da3098601e40728da480f30b8c6d180011b3e1a9421f84390d4201e42d585af1b4e35c429bc4e90a6b16a40e6839880f301e423fc001145901e629982e31b46130c0008d9f07021a9414886a3050a043427484a5002e04cc03c8cdf035a0d8c2e3896880f30b8c6d184c300f104a621f812885c700046cf8381013e13641718cf900161e3c3ea8d7108f620cc6d2447b8d4a1a7c264819d0ae10b8e27b80090002023465d815d1aae075c516408d808a020e03392928017017c9174009800200241c086a50d3e002c6d284c90ad228b42df8dac801700040048d9f0702027c35286a30d3e1a8408685330016368c26c84a90b6613fc3e88083119a2d4c5a38b4f0a820d8c58d8cdf0336179c1718ceb22ce36ac0468d5685c7027c219869f087a133409583ed193236a2041c00b010506c60eb8398811b451c85182d30216480409086450c921bf45c0853716c1002e000809f021a130c00586a50d462334252802989d228b2005c4c3000200246cf809f0d4a1a8c0868029001616bc6d38d7109d22fb44998d5680f31c246b840299b5a170c516400b801623745d78b788017144c28488df094900260008381013e1a94351810d001601e4261800906be00a45a3400980f2130c005800900020e0404f810d011a4fac351869f0c6618ec33d82011b82372c1ed8004811b1a9435184330d3e10f41f68dc905c60f7c0148b6911a614ec252850916cd01e60058009007e00041c0809f08661a7c21e8079099a0fb404684d9036237241ef8b6916ae14ec91241b182ce42f423f408d9b86378c1af83df16ad01e600584b3001200fc000838105a6027c35286a30d3e1a840868079011a370c1af8b5f11a2233c5b0914b16b614d4252877b0b5e134c8518de10dfa459c2778d5f1bca190c900408d80f2002c0008381011a0d7c2d98b5a811b002c2598001013e02343848ce30076433c3e985ee811b00046ba4079801612cc004803f0002027c2d5807909b213fc91287d307b6433c0b38dc080f316ac00584b3001200fc0008381013e1a8c0868dc306be2d1c468914b068a1dfc02287dd026605fc38f92ef1bc1002e00480010702027c352869f0016371426485690b5606c46e184d9244a0f6c6e0400b801200041c0809f0d4a1a8c08693eb011a133403c847b0e520f6c5a488d300151ca635286a30d3e37446e785690a0e144c46684a488f710fc21c8433087a13640a4873f1ba24a5c672408d80124fac000809f011a13dc1a08b4907b60f7c6ea408d80124fac0008381013e1ca423d83df1692234c1a0808d0d4a1a8c34f810d252e132467384a50a1215a2394c28508664db2326d167145914be3508ddf0f0e017223fc4d90b66485a23dcdeb252e33b2014c8d100510b8e5a483d91b8100ee01d88d88363173c6e640e58ad216f4516408d898633a43848d7a810700041a04029894a142c5ae400980020e0404f8d0f00522d1c9f5800916ae34441a183d922423462014c35f06c2345494b8cd4801334446848001013e0a1434f828f021a4fac00484cd0986501468c83411931002635286a3087210f400484031a360fcc46b8b4b16de002e5e984a48013002c1fa80091a02139c7a18d0480174fac35286a3087210f400584051e86341401481211a261e3c3ea8c5680531a9435184eb094a2f34469867b07b23462005c8d716961294275834080131a8c35083f107ea34047a18d0500ca45cc904878f044e1f5433b8c5709d6344a000c09f192a000400484d9001644ec0a487d1228e11fc68080291a363d0c8ba8d0480531364600400b80161334351869f192a4fac31d821900121364000809f0d4a10e421e810d1a16361c01484051a4e018c1fa847f1daa235c3c68d57094a0894279923b045a36aa014c00b099a3254086809f0052000468580f5068e32ec02c92230e26451c67591f91b55002e00484d900023254014809f0c9a002c6d485010fa2451c23f8d27036236a421e843307ce027c142828f16920d1c68580f90106361a005cc9500160f641ed8d1880170024000809f09b2002c4f44083843e082c59440098052368c0008c95013e4fac68983db1692020c1a34001992a00a404f86a30d3e00040048da3198e016404684cd27d6344c31d83db043203f43828d8f1bca05647a18d5e811b00a40048da30002331c01a8c95068e027c219843d07ce378c1ec92e318ca1dec3c08785228e43ac38c91f905c637946968f431abe49945eb8d8e80f31334046400989b2000464a809f001232ec0ae8d571ae233bc45e8da71b4a46bc3e8914723f211fc6d58f431a4d002600484d90052325400083470d461a7c072807904c3133410c93eb0c7501e664a800109b201e429988bd16da1a7c3508d7f256216ac37a8d8480f3325421e843307ce00a4000834709b2002407282d3013e01e46bf8d7b0d3e0f64632894918ce32dc25692b125c6361429a877b0d02) (ReplayFast.packedGroup 6 0x27c6bd929719b600bc02f800b22b9017e2d5869f0d4213a46be80d52782361434586ee805300d4000871b00be00a46bd8d79252e13a466d8f091af900a61d18029198d017e65b84f7000200d4058809f00b2002c5f180bf00fe00bc02f40bf806a02fc02fcd7b252e336a01ac05f006a32dc0008e790a660a441428035035a0e8c00480010e3610fc21c83990b4a019c8c440358746000438d802901ca000405883a3182e0c2434f86a1008a00d431486f50d2d00d600083a3182e039434f86a10dde00d464f8a4502630eb464840e5800239e40f283a3182e0c240a0871b05160a3c022834901ca13cc9d3933681cb0e8c00081410692305c184804501620a1414780e5040a10e414586a1051e10f407a824b023b101433840e580021c6c26782d90d46043497784f48107056c327405f8a660e8c000871b00ea017c04181410a120d22041c00107461c6c01480010746133c16c86a3021a4bbc2f3405f80ea14cc1d180010e36020c0728131023a017a098c5af1af213a46be40e580020e8c0a0871b01ca0476274800881cb01d41a4408380ea14cc1d184f70b66017e1a48001013e10fc219843d21ee3a540a08b4f070a4f241758f7a808b0004267804d086610f47a840358b66379a005c07505220a2c10b93c880130e8c516400180120e8c1c08001006a002c6db40358002367401a8db500120e8c0228075068a0e0404f843f08720d7c6018b47219e05743e98d59036246bc6dc4035808a00046ce803500ea00241d18381013e1a94351810d0986017c6db84b306be452c3bf87dd010605fc05c8db909d212941a18946817316bc38f408380023674004805f1b6e0d7c0228035013e12cc8a5877b2146130c16886a50d4604347018ead002e129427584ed023a36f46ac8dbb12b608646c4405f800200241d1838101ca173c6df4045800235cc0228001197a1eb40bf8d9d098600241d18381013e1a9421f84390d42043423d87091b6e3384259835f00761dfc3ee805f0b5616bc29b8db880bf1a94351871f1b7213a42e389690949011600483a3000232f4022929300120e8c21f84392545002e23d8d7280130004004800b00be36d42618cbd067e27f40418db880bf002c004805f0002027c6ce8db505a212cc26180b9026234346dd8ded0ef604746df85db04571a2c28b411d89a613a427584ed1b7236f46ac85230be2042c37e40b980020a2c1478d8905c602e427584ed0a1636f46ac824d02b208aa05cc00105c63624261805f0d4a1a8c34f810d094a02e44708b9b11ba14ec1dd88d08173043435186a5098612940008d9d02b235cc6ac811d23c61c2467d8ce106ca02e442242e3813e02ec9478d7281773624145828f09d613b46de8c511ab102362f08c8e80f3178437a400b8002367405d8009001601e42d58001191e36fa03cc001013e01e46dc8d891b660b8c046850285c7056c1b0407980be12a4000809f197a01e486787d309f6135c3838f551b79002e05d84f70012000404f80751b72002c171813105cd0d866b98cef1ab10b9e6dd8433087a36cc1a383e707b2172463142e3800236e403a84f7013e36240b283470b922d3a005c03500be12a4000809f0d4a1a842d58d7319de3564383815d00ae002c6c484e51b7a13bc17385a88017000404f81311b76002c6d940bb81760022130c7b71a1104c6351869f04c102ee02f8001013e36746d991af011b1f4c86787b71a19020e0228575087e10e495e83a080f300046ce809f224236ec6f68d0c80bf00046db88bd1ae5002e8ec90bd227500266d8800180020e04005800919c635d421f843905c500260008381001201e4005805f1b86020c05d808d1b8a136404f84ad0076433c3e983651b9210cc34f843d1a1e0fb41ef8ba3190614f427d40bb88f635d2046c17f00f20004005805f1b8612b404f8dc5011a371c29185ad0176338c1b290cd007502ee0058001033635d2046c00b0002017c6e18009087e10e40d88d5b02ba056c65f80fb1b15020e256809f087e10e42668d7508f61c246e28ce306ca00ec3bf87dd011a05fc60a8dc70362356c0ae815b010502362668133026201146c58165197d020e65f91211b15017e0008a2d0016000402f85c31b99017e35284e9087e10e435085a9073207346ba400b80f200041c086a5087e1a8c21c86a1021a11fc00584c309d2129402f80830b520e640e68d7b06be223a041c5c70b86361202fc6a50d3e16f42b4400b80f2017c1af83610016377c94b8ce68017002c23f807900be0d84322400b88fe01e402f835f06c2020c0008381013e11ec2e58ddf19d21c2459784cd19fa25d4005408380020e0421f843901ca377c67482e30c89017e23f807900020e0402f80831af203946ef84b3013e2fb46af8129165e15c4673408380be00041c0809f01060d0462d408388fe017c0418bed00020e040728009087e10e42d98d6102ba33240468398810700041c0805f01ca027c094808300ea02ea041cd7b068a16cc62d405f88fe00041c0805f07724a5c23d8ce70bde020c66943b988fe0ee42e58d7908fe0ee42e5805f0c8b000421f84390732020e0eb8cdb1aa60124004800102ba020c65b43b980be11fc0048001070210fc21c85ed03620ee42f78645165e33640ae808d1955191667a815d02b632b407d8cf68bdf10fc21c928a8773)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c429d896c838307044b4854111dd070629d853d11d1038e63f892e800f005c00f830f01120c3c24b848f05b2038c00381b903821462188cbb5102d07062ed8076837307041908337065a4102003c0e3000e0d842ed831103710d8616c807686bf119c220431185b20d7c10fc313063e390a0eac62106c9038e071831083730b640ea4007861e125c16c800707723abc1c08e58800f0d8424e8497091e128400383f107ae0c4c20981b9133e087c1b289650ad226a429d8e4c87af123c24b830f05b23abc28c8e5886cb0b6416e87c6800f0d8416c8763077239741b283ed12f20b844af8007069b11a4167c4592159001e1b083d705c2264422289931052123c24b830f05b23abc72c8515096e0c441d18e491982330c167899d08c200348958e5f0f761efc27185f10ed21c3c00385270a4a16d2003d22b0f661e241a6800706190fb61dc82d91d5e39642478497061e145416e846507d90d962478497061e0ee416c8eaf1cb2145424e82dd043e0f9c21684530ad2396c1b283ed801a100a1dcc48f092e0c3c1b083130656146472541b983722644208897c8703161403b437785ba46aa1b2c95f132614ec4cb4361861e123c24b82d91c8238f418f85191c850ba623482e886bf38f41a2c32b1c950c4616c83451c8239241888e50868b0b641a2831d065240fa1a2c2d9208a0c5c82f433f8a260d0219ec2dd0fc1038e07182d9067a38f418c8e3e867b0c941898e4681c70cb407143398f7a11da193c1e51d950bae885894485d30b7494042e785b60efc4a842e385ba226c94088ba843f114430842198f2e0d9a10bc85102d2244a0d8c2170362264a10bc40f12fe06c61db8848828320c41d6888e81c70b6419983212079035e021935e81ab0cfc2ef851c817b468c19380e280ff1224249856c80a7014c05e833500fd027e25784fe806b18bc62e402f853e14f422486ae80530ddc2ea83c280172dcc64f84f918e1002602082e880030004004800b005e0f54014402f801600246e080010e36027c0178dc309d613b401a402f801600246e080010e36027c0178dc709e213bc01acdb10e661c146e5402f8012002c6ba80090016343c00080b10402027c8bf8dc5235e035c3e940298612305c6ba400b805e050406a803500520004058800b00121c6c267804d013e06c487f42038cba100a0d8c60104021a7c35083d50c520bb40d88b7316fe2df4556846108ea1ef484d9325168506c60b2815b195e32f465a800509e6333a017c14101aa00d400580010162133c73c809f05220a1474a929d100618a40d68b51005e4eca0a0c0010162027c219843d06763a549678ada81ab00a400080b1099e39e4026809f05220a1421c8433087a035419d926901123a5440192cf00d206b4798802f18d636fc072c3f51a6d035600080b10016086438d809f01aa32f46da83390175035601a80010162002c10c871b013e1a8c142869f0d420a3c06a8e9506122fd419c83c101ca357c27986f50d2903960728cc681ab00d401480010162002c38d8201013e0f5431480d50672344c66380051bca13cc6af80e582b22f5206ac03500021c6c2678e79013e0a44142929d10062d440d6802f1bce13b49d4403580520004058800b04321c6c04f80d5197200d46c784eb09da0ce405d8d970e6e3a541ea870481ab00a400080b10016086438d84d3009a027c19d80891d2a362403483d5017f31a46924035800202c400582191b12002c00080b10432342465c80310052133c16c809f0d4a1a8c02c80351b2e47e438287910f1e0f5438c87d506121e7c04083771aaa14e48b391af1b2500d602c800b000202c410c8d0900521c6c04f84f31aaa1e7c0ae8be313f635ba014c00b000202c401486291cf200d40058d11000202c410c8d8d0e36134c04f90f706760ce46628dcf1b6600c40b2805923e900d6148828506f20ddc0d68ddd005f1a7c35088c480530004058800b0432363474a830906760ce41bc8377198a373c6d98dd114620594523400b8002133c219843d07d6013487f400980021c6c00483a309de28b2004c00b005e00a427b8001016210e421e910f017e00242018b6e801300d400440459aa6056c6b74035801600a401a80010e36027c27880d522fe01146bb40d59ac2056c6c840bf806a000406a805f22fe02fa06ac001006a37448bf8d76801700bc0058433087a1d0205fcdb707e60172017c3a30002133c16c86a50d46193401740839b7237cc1f98dd280bf35cc6c083f31aed00be1d18a2d074600041848c171aee000438d84ef07460c2460b802f0106341a017c00100161c6c27783a30612305c01480b10402027c02f802e8107000400583a30612305c014809f07ba35fc02fd121008b35cc6b78d5301063602017cd7f095635cc6a98d8100ca17c48fd917d0c1d00a60058035000200a419e8ddf22fe35e2014c0350746000438d80b11cf2027c87b8e95028200a46b983d504020a1421c828f087a087c3148d7909d61474201855f0a5e34540028dd08053000474a90f7001610f48908f7a8017000400580351b6e45fc6b9400b806a0e8c000871b00160504101917f199233a40148d91005e37a406a853902b2377c2768d60805f13a41a4402980020e8c60b80450611002e1d186a500020b6435184cf0c9a32dc05f8029006a000438d84d30162) (ReplayFast.packedGroup 6 0xdd417f4193876e44b2084c51d09d6042428c418b822e062a00bc56528ea1b02003c8a3000e0ba44574007915e001c0c9876d114622ec00b8445092614840f888eb077616d200bc1930f76228c2e4801705b611cc23a83a309264eec0d8400783261eec00388a30b92124c4a5844508ea0e3412241d58c4608820c9d099000e221445d82b3114617244448193116a1a7c0ea8895088a0b9c122889b0f8a3c343bb887f05d622a4a04838110da3de4164829510f10b9e44288a305ce22ea0f8c1f11109123e1db8394869b0acc230844906990fe63dc80c10ded0f961db847687af0fe46fd438d802e0b6c1d193ba870322ec83c887286cb118483c4361876e0b8e15c83e485bb3aeca46900e85b311841eb42cfa67205540b18fc0838305940b08e10803f288c00f815320ad068e0008d451a7e0f646a641418522070204ac1a30005007e7cb81571f99005e45182d905ba31fc00f8017059e15d429080951109007e1678140802f005c00f88ba859f0b3c00b82db05b20b8c9b285bf0b823fda171c3bd002d0b3e16d82d907464d9400b85bd0abe14cc1d18365003e0b64167886107660d044ab42cf916a0b3c40f909b08921abc14f886c859f118400b85750d9a0ae42cc887283970ac416441c1800206a209ad2332451040e15290c281c714ec2dc401785c60b3c1c684b5215a115445183810aea001c24e85b30a5e123c2b483a305b21bd42f780e30532005c0e090831dfe41641ed898d08c2236a00bc57511460b8c1d182cf071a0e04003849d092e16a42d9852f0bde12d485680e305321bd4081810108aa123c2b4801705b205cc0d781ad03960a4c09a821506c2383484f897e86c3064c1b044b591460b8c167838d070215d4003849d092e16a42d9852f091e15a41d182d9050a0a4400086f51bde37746d68dbf1aa212d42f781c10352071c6b48a3b1a3917be4a080951375172623088ba8b670e041d183bb12a6255c224823d056624a2167c8a305d21a841718575071a42b4167838101c6215c4d8896d290e26da171c2e3000e16cc44445b585b60b6422c80a907050b8e2ba88a305c60ba400382db05b222a445d8889110a0d0415984f70d9a208441188250e1e1e643bb85b725be3804299888f1dc222d22d9c497091e0b6428b8340896f0a648af434d85321082174c6a1069a064c17486e711690ba6249819305d2007c24e848f05b212dc2b4852f132e261c4b7845f081e0f146ec8ddb20a6420c1adc35b0f39169651483ab144111ee133847a803f22bc3758469003d14e623884b38f2e1efa012c2bf0965007e8f6801f05b6009429c459386de0b1a2b8c06118b114e62ca80b7074114de2ad921c8a5f1124223896e8a4f48842eb86c08a4b157487c45158ab643e2281c2a90aba1aea27fc2a91e250d9622b836488df11bc27aced71c6d13963b792dc896f11a41c044b38b2e077a250c55d0b25124e16c82dd18fd11fe155810488f707d415e93f688df38c4191832f2029104614c903287db0a74857908087031a7c22d90ac842f0ae43ef419385b20b7410b8381126a11240c9893918fe24bc84088170f32210417183df876e11d20c9c21701c60b6416e83e9000e085c49482d90a260d1c0c9838104021a9c24784a10c7603ec9fa4193842e24d422480071252038c1c086a705b20b7463f892f2102205c3cc83df0a261bac1a089450746064a1efc2db05ba1bd435092308703001c10b8929042e0b64175893501c6241449c844905460414420809b076e0b8c1b8847511ce1efc98887210e1e24b4063853b00ea16ec27b834685d70b641c04217842e0bac43c433d8f7a426c84042eb85d6228c224833d05b20b7463f833f11ae234c22f90812196091219fc25f04d90bae10b82d905ba1dbc84d82eb122631fc840897c85d71dd43cc876f2136085c19e82dd08924c943009185048a117c4bc90811215091623981b108e9085e13482dd25d2085c175860125ca07d4224833d05320b8c44d889510fe103c75941b1848a0b641d1833f03610ee61d6912c85c71174230845f05c5085e100821685d70cf414c8449264a205c40c87990eee0bac161825d11ae234c22f840f08e50bae134887f1c0207d424b848f003e005c1519419043600043808f7906ee0bac47f4377857a2e6219ec3b928ae0ba41bb833d11750dde14c82d905ba31fc9b9897d05861dbc84d9081042d0cf61bb833d04b2097445f433d88c20a6419e437788c2112417482990d4e001c1348377264a18041ef82c30eda4264846863f0d221a4c37a851311110f7e12e886487af0eb423a4377a8ae0ba440688190eee0ddc1dc825d11c60b9e84c846105cd0ee6a2b887e86ef0b0c16382b3124d0cf6161876d21320b9e846863f06ed038e071845b1281038e49a82d905ba11641dc82e71262103c07142e7885a24d4173893908b20ee449e892d0a76127424786a70ad20b6416e82e908060cf437a89450c7e247482c8461056e1b2c40f909b229a0f6422a892e87730ee449a82e712721a9c221849d091e0b6449685690a76414484186f50df20ba4498845f08de1ef484d914d08aa24bc1ef8ef8877324d417389390756116449642e7926a11644968841075a24d40038929088610b416d82e7077e0e5c4a285750b3208f415c88f48703144c1df834086cb0b6c16c91ee86c3)) (q (ReplayFast.packedGroup 6 0x27c117823109b6095c34c869f0d4217c4321850118f631f43e88687214632a46f88c33141e06d414c91550589014e0318185011604a40f88225048204fc04f86a116aa136c00086990a021f443ea90a304a6283c2be81711b8e352c6538033024a1f0c029829b04f9027e09f8d5b1ac6027c02c8d58827f00040ae81631a710156120822503e2018c04581850252000402a8d4b1ac612bc02b813e80ab090411281f100c6000434f86a109aa015402b82e7246a09548518d3b0006353c3e885b10d024a1c37885d71a910156112824103e206146ad809f00aa03dc690409f800234e401984d50b621c5c04f42e789aa00043508057246a428c3e892e704aa34ec0018d4d0b622dac9438d4884ab12bc09f424181f60894031808b030a04a40008cbf196a332c65984af02ae39f465e42258116089404581850002351c6af815514a207c604581f0825304a46bc8d750ebe04a41208d79000234ec2578d5302ae136c3508c7b0a021f4485191471ae61a8c032830b24020fc43248ea91b0109066bc80011a7612bc6a9815709b61a1c2808d7f0fa61cd45058d068253172c8b781288453000425784ab1a9907c60f88dc31b9e0ccc112c0fb198d07c607d8228830b28b40eb8128827b08a46e18cc7063a36d2072c433087a141206ac6870c69022e031868b00d314742e185db1459018e0008d5100d236fc0728de71a3a018c6d684bb1bba0c4c512877b228e022c6b48065024247ec1f8824106ea37ea045c0691b7e03946f3813d1bba34740008d5100c636b425d8313144a1dec8a3808b19a20f6c21e843307d2479c0f88f551a6e0f5c62f408b84ae00046a8815523f235a46fd808b1941018e0038dbf01ca379c09e8069098220446fd84e31a3a00046a886a50d4610e421e8ddd08060fcc06a8063129a1e34252822509da35a40aa806519a203e469b8233247503566ee80e51bce13046df8069086610f4190831919a2373402383011b0a0fac34480d4827b03946f38dbf00d210e421e813d030a1a0c12084031bba09541908b36830b03946f38069087210f40c282e923020dd20c2c439087a100c0c242559a6e37ec145828f05ce35a412a8233166506165b780e51bce0fc41ba81851bf50dd635186a109d619b20c2c1851b7d04f60728de71b7e01a409e8b5104831a0c6fd818587e6377209ec0e51bce36fc0348b4b030a37d426f80630f221d140f88d6900ca04f46c2823f836610fc21c86a11642177c1cb41f1887210f48f3840480c704841858d6900c6479c69b4185800e03946f380690002354435286a309d223248de84a51bf213046d692a11a3903966df80011aa212bc6ee831f01ca37ec1f9830500023544142843302ae058c6b481f119a1039603480011aa203940ab81631ad23d5466840e59b7e377418f80690d4208fc6508d69179a12240c28671044e09040728b88830b36fc0c28df51bba0c7c0008d5109b201a421c843d07e2101409080f906ea00cc668423f863e13640008d51095e19f42808df90fa61cd45058d1c830b36fc6ee831f09b201a40008d510d4610e4350843d030a35a42788381224e08fc7aa867d0cee33446fc83f102c649c48ee87f28703001c35186a51b7e37740c28d6922ce13c4087831f09ee10e421e8dfb08060fcc635868d0c2a132c62f8dad07b634720c2c31f00023544257815700ca06146fd926b23ba47ea0c2c065000235440ab831f09b212bc242813f0fa2089c8a3818486eb00046a886a50d3e1e243c787350faa1f0c04f817f0b5616b42b58dee85d717c425c85c517f61ffc286870b17f214f42a3406985d6379c0348cd1000235445c88dbe85d736640008d5100d23344142828f1bba0bac1ba8df9043a1a441048bef064236fa1bac00705d637ec0348cd11b3237740008d5102be00cc35286a3097e0dd425284ed1b7e49846b4437585d637ec0348cd11b3200046a8810f1ad220741038d1c85d7001c1758d990002354435286a3050a0a3c27582e900b619ec00684a51bf20874104890686c711240c342eb9b7e001c175810f0d4a1a8c1ba8de709da0d8c2524375800235440348b9119a10bae1138d99000235440348cd102be35a46df920105d61d0a1b1cd99000235440348cd102be0a1414784bf098226546fc87f5061b082459342eb84a62c7c6ee406980d23612174c6a30d424eb2173c007021e1a94351831f0626379c6d684ed098212920c2c4ef0d461a84407867707e20c2c18f800d1bcd01a61228d69030a3664173805100d236fc69b84e70dfe1d0c3c7830d07ea3772173c285086639dc0824245850a10cc0f8d441020906160c28d9900023544148843f050a10cc14793b502a6347410d8d69040e5104035929919e23a846f781af070e2e2c6d641859b3200040f88245276a379c0c28dfb09ae0ba20c2c0071b9a1a9435182e71ad2043ca208f7509e6129467881851bea131c26a85b10e6236b2173c0011aa212bc26d82e685d300046a884af05cf14043e98735227a3472122c00703e236640008d510d4a1a8c14284330d3e0a3c21e82451ad2054c46482db1bf613ac25284bf132a13046fc83e719310b6e145828f0c7e09348a24245a8824a640c241f19b9a377418c8dbe830b37bc6e680011aa20a4421f828508660e1467881af06c606145ce41b1820a0fa41f5804b0996) (ReplayFast.packedGroup 6 0x8043e990cf0e6a0024785914307aa18ec2b984c50cf233242018ccf0a820fcc636403b82c200ec05e41098fa649ac6de8679224d02f673d8d0c8077058473d807d095e3b3c8cf82010fa6433c00483d528821a8c34f8d1919aa18ec01d84c51a29027e000843f087210cc21e8d3d1a7e48dc26c809f0006042465980bd1a7504260b292b4817b12b400094411eea335c6a585b101790156002873d00a600140228761000201546a2816109ee36cc26c87f706361b246e081090e6a1f4c27e8dd319de35da084cdb309ee1fdc0008d45087e10e4219843d0246510467240558ec2000419b831f0662350465e8db102c249a46db80551b72135427e87d30e6a048ca208ce080ab33bc6b94045800a011418a805481cb1184406881721321e6436685b108e90166300818680ab018c029800500aa000434f8b53051e0a1410d8b2702521804145843d0866020c1268b310d422d5415b8b4d1676112412c8410808b016403180450b9617842eb8005052210fc145843302121d5402392bd03c603940f380a9070904260318053000a01540008285051e03d433a8109043619e40948b2680ab000408c80551a790466000816102b634e2022c0f500a60004002804500c60a14145869f0d420a3c125811d16622d4c5aa8109169a2cec31f8119177a0a6410e8825164e1ddca30411d80a60014145828f049600040228285043635bc6bb8d531a0e348c77e841309b63dfa08cc4390d4210f433c811c82131a845aa828b051e092c5988439087a101c3f48b4a810719e42b9919507d10166647806280ab05840ab8d54800b014c031800500aa177428e86850252016202fcd8d0412375202cc00500aa018c2ee80590a3a1a14219843d01061304023805e81774af406e4083851e001403180550bba016428e867f0516014c3428245049a0004142821d087210cc350843d07ce020c5948bff179e100c5fb8bdb0c9209746cb4083851e0a2c1268001050a08740d180bb02120f646ca8d65010637da084c28f051609346c68d5d0106375a05dc28f051609346c38d57010636aa02cc00500c601542ee805300020a14219869f051e10f402c8cb91966331428e81090d0a333c10e8ccd041202ec27692990a32332426083e719760f641758bfc8177333c0008cb319720a2c1478cb5049a020e0a98b2480b3001402a806300a6016202fc3eb060101662ee851d02121a1402f83a30106230c02c8001051e0a1410e8d8d1baa057c1864059887a10e42018001051e0a1410e805902be2c9c5a582091bee0fcc6dd4059887a10e420180bb1b2e362402c8704817700041478285043a0f5405d8d9507ba342205dc69f02be32645b18df7021636ea041c001051e0a1410e843f087210cc34f843d1a8a35346a78333080648dc02c83f30e0a2fa43048c6c80bf000434f86a100be01e4001405f8bba0424019805f0982120c28c84ed0176020c0af81551aa902ee34f86a100f2230a041c28f051613b4126843d0872100c3508b5501762d2c59886490106375c6cb8d67047e42aa02fc05f0d3e1a840af806980f2362a02fc5dd0a3a1a14000828f050a087434f86a1023201e46e08dc913c2367a02ac00500aa1a7c351806300a604f409f8433087a01a402f84c107ce35dc6bf8121196e35c41ec832d17cd046621e843307ce1a7c6ca81711931017e33f813d05160a3c02f810f049a043c6b793c10231017e00386a30d4a19fc34f813d027e10e421e84a5080613b4090805f27822caa034c06900c505c66c68d87065a32e209ec001050a0a3c10e868500d104860008d6f1a7608246bf4055800a014c03180010d460a14145869f051e03d410d81210086472c1258055027a04a409fc685182504f621e8439080e00041478285043635bc6bb828b051e092c6918d81045a0fdc5e84129800204a469e8d4d0416340a094c81304120834684408d897a0232090c43321cd02362e7856a811700046a782071a35015633f82e8800b35e403180550116014c6c7806300aa00146af80011a8e331c0af82db1bca1a8434f80790d4a10fc21c86a1145a172c2778534800b00046a38cc70066363c0af869f1b6a016404580810e2a1c4c8678735228e161c6f180051b4612ec90c812507aa08042b98dcf0cf247ec6f24005800e043c0008d471b1e1a9435182850d3e0a3c265821b1a26129431d820709e60f546f280051b9d022e34f86a100f204f202ac0011a8e014c6c78063050a0a3c0468dc301ea086c68982071b9e34b421c843d188a36d420283f517d1014e02a808b00c6014c0468d7882170164190841a80ab014c031810b0242354c02a80fb196d0156094809f00aa058c6c08d77066e49ac3e8914723f235ca094c6811941048604f805509b6055c07d8cb71aee0cdc2808be50fa1042e031808d00a5027e000808d1a75015600086a100a9014e03180010d4208940298055895e12a41148d3b16d63522029c24100c60614045812903e2089409f8055013e015c113800100a612143e887d5228e094c0858f6f1a9d042e02b80010d421a0433883f102423dbc6a04053844a018c0c2808b025207c4120813f013e014c3e9848480a706d40b8822500c60614045812903e2090404f84db02161cd4029922a836b06140f88225048204fc465417180c60614045812903e20894120813f00aa))) (q (q (ReplayFast.packedGroup 6 0x8c17580ab069e040407f849909220074251803916ee156c37683bd13ca02dc27191b30a36235420e84ac89c70bac00a8023015600e405b80ff16ee138c2e184fb821e043427d44e3893e126424884a31752138a05bc01500460bac05580ff16ee0c7400e85cb09c6072405b44e3877a0e6a256c017005a05a201cc1ef021e043427d801500460bac18e84fd057602ac24c84910a320eec43184990922145c087810d007212b408684e301c20e0c3428fc91dba3cf47e983b7041a245201cc4990922145c086816911da243c1188039022e1a2c79e44fd802a008c17580ab020203fc24f84990922043c086947109fa11a42d4886309ae14641dd839a89fb005401180ab069e0c7424f849909fa4884360837b0a0113f6a388015004602ac1a7831d09fa48741bd839889fb0d3c24f849909fa14068b8839689fb1264087810d0776161427dc4d710c513be14b84450ed5139e155845b0a4d0e0e1c1890304ba2402271c113021a1ec226fd3dd1d61136e4928259122d136615982b111f9135e711801e862b043c088831489a70eb41db89668703099c1c0424d84ce093225dc2b1185112d6089810d100912be3248b7a895b1a2c07d93e289570964254c29926361ab2253c40f084112963bb8e0089430abc43d449d889211ca24bc4610d99124e1db912e890b10241e9448388923a0a23fc2b1084110e615f8438887f303ca044439821e044493b4437841a3b72070c10f021a3d3c0708fd688670a7c29e83b111b510761e0933488371b342d7847487eb0fd470343e7936a0f9c48b44199e963e940aa8e2c87ef19fc12643f582b23caa1f9cf3d1c3e05547cb43e78c1226021ebc81510321d343bb944704ea0b121c6c25904d90e1e15988b6870b127c24892a7163a0aa42b6438384b6097c48d438181de48421bac62121410c7e0f284a0863b1a7c15590b686371bdc86843198cd63e0218ac2bb03c50a0e2a483150dc610b421b90d1050614c218ac27f051243442188530862702f4889430d8cce0902185c5970dc9077e31790a083b3180c4f689f10a7627ca045c1df01160762062c0c50e4611d2182c21f1c790c0623292a885e3496c87b81dc82f705ec5d242eb88b611fa174c41305cf0ecc23b42db897e434a145c45f044909f63338663007509ee14c937e84c30aac22d924684ab0d3c155845b0ace42cc054931724924312129c6590c2608fc120424b82e60284059918c84930f1c8d5424589660d9a120c4670db908fe2d0859b007508c608d884e810f021c042802a845f0aa4a3c8a3721a2154401d422989de43442948040844b1114239420b85e2029c1c14207805a1bda0f8c28f0d3e0a14000821b0c7507a602585650606132c3604007800e307a0bbc00702ed075e0038f34837f001c20e41b5800e1d220d5c0070355068e003827a830b001c4d14175800e18520b8c00728fd059e00381be82c3001c97e415b800e50520a4c007265104f60038f528253001c9f64123800e4bba08ec007243504660038bca8213001c9c340bf800e2f0a05ec007264d027e003922c8117001c9374081800e423a03ec00713bd01be003858c80d3001c97a4063800e1dc202fc00724a9015e003854a80ab001c9294053800e05d2022c0070c31010600391228077001c252402b800e00aa014c4db00ae057c0198081095e1f5a004c4670cb21b72002c0410076002402a8045000a13dc029806300be00a4349843f087201a40eb839919de4f2403591d080d310fc21c83a1072e01bc9d881c51d424f22014c007021e13dc00086a5052210fc351828508721a7c14784cb22ce129410d84d30c760f54034807107420e5c0148803035e01f48e893c880fb17840f44069800210fc21c8433087a01a40b0923718d2347a034c0bf1b11017e004805300021a8c142869f051e017c265821b0c69017e029805500020a3c142821d02522fba020c03b00120154022810f000a13dc02980010d4a10fc21c8433087a010491b84d900d2080402f84f30f9a04a202fc43d087e000421c8433246e017c351869f080631ac34984cb0c760f5437d841880d3011401d8041087a10fc0008439086648dc02f805300aa0a1414780690c7e100c10d8be880d3001c022803b008210f421f8001087210cc91b805f000a015408786a50d46353c27984a5094e0c1202fc00107e20fcc1fa8d4f0492347a020c05300aa0004142828f04362c9c0038005095e014c02280550d461a9408780090082132c25284f30076017c03483f3060901a66c482071a19017e0458d968083014c0948001051e0a14029821d00aa2c9a01dc055000a014c0008d451b1a12bc0b08db3233e1f4c39a913d1a21002602a800500a6018c01d8da1000235140208d8d02c212bc351869f1b663b3c8cf820100be1f4c867873500123c2c8a183d50c7613146e881670a7e15046bb81191b8100ee02a8045000a014c031809f095e00ec6c38d9d02c2467c3e98735227a342a01dc4af0d3e1a8401d8d8909b201f40b18d6f19723dd46c980bd09f616c403440bd8fa6433c130407d89b20524684403b895e1a8c21c86a1087a058403e803b017a4ad46dd8109008212bc351869f219e1cd40048f0b228604941ea82010c7613146db81670a7e15046b98db10233178463b40bd895e1a8c21c869f087a32f46668ecf233e) (ReplayFast.packedGroup 6 0xe0c25082bf0daa51c40d584df11f10256013810f10c60434011801f016e03e434280dd002a00742ed85130112025406a890f0766241a07cc8530072009c0868111021e218c011801f016e126424885170b9e06a42e180dd0cea42dc3798439057a0e0c07c88f928e2137a07cc2bd004e12640878863021a008c00f84910a2e00e405b85c30bb6023426d88b081bb043401181b681ab218c013810f021a0fcc20c820907e90236013810f10c60434011801f016e044c046827f054e0a8c4728903022e3cf41c183f712750236011801502260354a0c8027021e218c0868023003e02dc41f8039127e0354472849f011a03e42ed84a3120604fc0908117216e3cf4795838302b224ec1c082bb1c0e51c406e40f9804e043c431810d003e02dc24c84910226145c49b86850a7a08747e78f492012082448140d5907e00e4013810f10c60434011801f016e127c24881110726069c2e780a90ad1008e06a8269016e044c08682a30446126407c927b0922146c11584a3004616f43194023821a009c0889097002a008c2ab8213015503e601384fa81ab02dc07f80d50d1624ea06ac0ff120609ec05b8491094603544318027021e04347a3823101f20b3c49d820d0d02099c7958f031e9a08cc48d42cf90c6009c087810d1e963e940ab900484f703fc01c883e84270c8421d90da81ff095c05b826d0ede1d5c3a58863021a043c01380fb1e8e08ac2ed868b093249ec07f80390426161c175883d106e180404d824d822e253a07fc26b004e02dc3798439096a214ca3880ff1bf908c64318027021e04347648edb02ae3b8a05bc863004e02da0a9c863004e043c0868f411f36054c7e341c9852a1daa0aac5dd0ba6487209ad229026a41dc1978e56824f049c7d88f6102aa38ea083c44f04f5040616793391e7605747c84027910208c40138101020e079412681c9116d093614c838705921dbc84d888b0f8221a20e4c1071c021db484c8101004e16641de831503920c74455889716f63c3431f824d10f50c761a793ba862b0d3c18a92ed113e21ec44b8649177908c6013810121ae1bac45541078b7a22c2080c5bd1162040441f8107046213640808449076e490c0f782a708ea1ef484d831d0a764c444954107926e040611880270366041c3508100820f0e1c45b829905921db484c844904f63a0c258810708c21dac3668bbd0a4616bc26e85f110561f22118c2310b7a1bd426cc6a1004e040615f810103dd06ae41688b110de2204452887b076e44bc2248e83112e06ac300939f10ea083c4484027804e07b225ac6a1057a42da013c0271101040615390b6804f16f40f3802711621a8415390b7055a0af42a2855f1d06180425a886f10c621ec43a88ab027610743758c6e804f079c2de8027128623f442e89b909b2442c3b7909b0a8a25c42278e8304f6180429985c1020212d448c9081131242844cc89ab09c70eb48974027910216f445881e709b2009c089810d054e15142af81870c02088c271455f88924d2a2a2c0a90abe1702013c1e70b5605fc2de8015020e0074013802310b2209c41d910b0eda1dbc3ba909921361e64427846108922ef45dd86cd04f611d431f84dd0c0212c42f885750afa14cc1d188530dfa1f642a28359074a210c28985c10d26040407d858b07d63ad421a83968bdf0eb43b545c98b2a2eda2e2c3b706e106ae00a8111003a044c0868023054606ac10e82ad1d11136e224806108d2136c3b7909b290a23c42a0896b271a51c432545c18222043415381ae8b7f112413d45bd807220b22dac0ab05d50fce087810d07e516ce34985dd0d21080e1e38465040516c622b86c08b5b3e248e486dc8b531f743fc435187920d421bec467078e0df495245938c42285a2c6c1e52169161e15587588b0b102407c83468acf119c2b3456b87464d322a3c6eb2746099c32d85890b1e05d4348436f86de502220ec2950a8d058613281608643114420e41f18d4607c2105c4590415087e190821e8acf03bca36455380021d92141c6e905050dd6229837486170afc1854035854a00d223ec4570c550a1625f847c82130a240844141850a05022a5c5532641062614d81888a8f09643ae4535854606920b0c2bb02c114c6158892082ef048c0bb452f850e1d1a08cc499023114a614f92f2817f099405f420584d20812148c26728c5042614881088a4f119c88c817b04f91486233827d0dc114761e383728a331b9c95345058dd22dda280c621055644a498083ef0d8e0baa27ec44914bd134e0b99314895b164c239424d8226043c12642138552084a18fc69f28ed0c76089810d0d5e1aa414e86010446240a16ec2bf052508ae24c84910455084e2ae8392832f0aa418f403980720c72070c4610fe100e615682dd113e220401c84ad021a0aa418f84d301c2229445b888b08c2111c89692df052a1f1443a819704250b7601c84ad055a038416082dd09c7227c44088b7111621d42308447090b0eb42424389888e0e1614a819285bb098c10940e180720aa434f811102260a4c22d84ad09c648742ae88ab070a0bac11884d3057e51c4087948901c23fdc1c482dd10dd121614a912c8713009c25186db0db20e24242844081c303dc070886289c71b9c45544db89b609b2256c2a9022204342b380a9035d02de087810d27c603ec0704039802a)) (q (ReplayFast.packedGroup 6 0x1ddc13b82c884f311549cf83c70ace180443e84a904b222b49678876838f112417788b91106223419c8893038e10544538887115a144c32c82790dd61a341588e8885df22e419c8893082a221c456827b8cb20d3c16783bb27760f3420480f506860bbc09142098782082206cc0d908c21124054833906ce104c13d827704e222b4443882f11060d8c0c98601114e4c04289888d075a2fca13dc27b11050d9e06c889886732264207889281b302a419c882f1106118422482d105a60acc14c819304f6224c4538415110e22b42898bf307460eb44468465069e4eec6cd948101b109ee230844904f50ce69cf860106c6220a191d48106820366177808c815302a445080d9069a220a06cc883114202a406c8323113222cc449837511590c8e15984610d3a0b5c16a8445070e1e7444c88b3105e095c1388193114e22b4190c6ed00aa19749eb431d8aca161a054c0a911590c562c7830c845b1a7c1be82ea83bf116c0ef42198dc21b942ca86f88153036410c88b9110622cc054882e838f0eac18a40a9863a08b444c84490532223419086eb114e0f943de87c521361ddca42802f22160b24299886b10e20abc15380a9029e42d40e3838110f90c860f082bf10e2442c3ba91ff0f320f94453422d92c6263c0b489110d4208b47c2897a863b226418e832123fe2682190c31d075a11dc3e287772216229c13cc65908ce0c2c438421984321b9c45c421984320aac16882d7243a4884953860104f226b44b9898b088a156c1f089b30f421ef44d683e510bd09e644c922104e70c8490e421984f20aac16882d504321b9c4d689b3088e0eac191898b225214cc13983668647111c16882d705aa09cc1b385330b0e18041f0923d08ed09ce3ca8338843309e4155921d24424a9c299860104320c8444c421986b209cc16882d705aa26b44c589b307c20eac10c87a486431314088427986b20b4416b82d521f2164c50b80550dda14cc0f482730c020c841f087a50f2e0d9c13c898f04aa26b2190c97704aa262a13cc3a3074a09e4965899a84f30954925895484ab163c00440d991420364446882f08be09541d6844705a20b5419182ea84e709cc4bd844b12c509ce222844712b1036606c82559166228422f84490d360b5c16a888305321e7413b8420845b113419040d99142220c06c822d08be229c15582d105ae14dc9fe86ed0c02260c222923f08e508b628088ac81b3117c155845905ae0b4c06c8501020a026c42a83b7091e11dc12b87bb0f7e1e9c39083fd1946031a06cc25508be036416b82d504ee09e43ce8225888a224a06cc45f05a20b5c06c885f10aa211c3738445044a48843de86011c11036622f82d705a60b541db848f08ee1eec3e287a70eee0fec1fe82c901b208b41398271052a1da42228983123e262c23d890884ab0acc22f8393076e21542808255108e20e4222829708410e4e159839304aa0acc23b87c50eee50244354393a622140421f88f2870f0b5c16a8473070e1eec13982710ed10e1e16b82d5095a09dc13c879c87071bd408d41e98556116c0f482ea8647026c29c836886430b4416b90810c121e8a18ac2d105aa0a642278314863b0a64227831785a20b541d783158a763e4c8af431383ea098c8c942e58fd64eea167c65923550ad609083eb0996496213ec66b081109ee34d82d705aa12942154195832a02aa129d4430c5e4daa0acd0311cca05647e0423f82e60a040fd81a90b1a012400f42338466415418b906684670cbc191904284630d3c155847d04c2114c34f844106a202f41e58081278908be0b981e5289508ae2ae86e9243908a615a911484270b5416b876684130bb42288c7f042639c41e583c90082028c043943c83af301c64b8609194906de27585170ce60b9433785dd08021b8a0d5c46115f1061623a8461162905de22382d882eb38bc0ac8fa682e30a1c85c41678eea1e643b6909905661184224841b0b7d058614c876a82b71fb43f7909921364fc20a9d2eb0b0d041e29d8106824b08346118124829313142958022802b0054290413f802a151a09ec0150a4d04a600a8312810f00540434123802a08fa090c01504f9047600a8228822700541174111802a094a003c015000d043e00a8176821b00540eb40ff802a061207cc01502e9037600a817081ab00540b340bf802a058205ec01502b502de00a8148813f005409e4095802a04a2046c0150245020600a811c80fb005405f406f802a02f2034c015013d019600a808080c7005403e405f802a01ba02bc01500d1015600a8062808b005402f4041802a015a01dc01500a900e600a87cc805700540224027802a0102011c0150075007e00a802a803b45ec35e4015816e009c0878863021a008c00f8015003a128c06a803901ba04fc04683f31e7a3e5c7e988d50112054c7e2830f1f9601941ec92af0ef6451c8fd8fd50cfe0fbc1f3408d812a09fc0468027021e218c0868023003e02dc089825f07060fdc48b40dd8546025206ac095054616f442c80b7011a009c0878863021a008c00f8015003a128c41e813f04be0fcc79e8fd311aa022425c88530c12054c7e2830f1f9619fc6218fd4812b02dc0468027021e218c0868023003e037407c8685012a00e441e825f1e7a10dc7e94095905a023405b80950dea1a84013802310c6037408784b5216e) (q (ReplayFast.packedGroup 6 0xbaa2afc4450abd07ee0fd831e8b170194087850d1d7115fe03a802c894b12943e241a782e607940d3457d852a2a9a2b4cacf0b562c5c37a8107213a0abc27b82911579158e222844715c1157e2238c848aa707245518479154d0e4e1c9852d0a8e0eb4223854b0ed60a545518525154d152e58b85251621151e575852515cd14b6564852515990e4e224852d0a8e2b3c5498af905620e4a2a3c52b0a8b0acc230829d089244b40c383ad0a731824570452d952e2a6c55482990bdd14ae2248ac31582420486582d88a53096430484a88a4f1824552452183ca05cc23382bf0b2e0c2c35f866726c5140e074801e89f728cc1d58a4489bf021c1a344db80a60a4a04bc09701da4eda26cc6590811134e1df82e4896701bc95c44798dda0aa42ae822f0a050e261c48afa88e328dc0344451888e1054170847106d712cc1b5438988a20e2405c851515fd1146562845108f2273c5718447075a231c5384479871202e42928afe88a32b141c484d30172273c2288c1d190e2eac0a68479088e0a5c1dc445195c62c0c5388a890dd20274228921c89a702e41158525193905e60bc801e87130e2457d44bd814a007a1c4cafd15fe273c05c84bd07122b141db84d30a022c0c53884ef15dd134e4e78389158a29c42508ae287132bf425e9311158a2bfc4e78479029a02e425f8a9f07122b8a0a9c4f70d0a054a25fc45b0c4609a461391e105d512f605c8aff02230aac28c8110896b029417543e188b61b9c1f044a382460e5a250c297076e111c04e853f09464b7c212836d0f361ddc3a884a089470a5c3de87c50e961ddc250c43904ea502221cc09d0a7e06321fdc5630aa2008a121c2430bf650921fac6eb259646a42ca865100ca179205ccb01004b2bec22480b9139e2b1414c8025029a11e489685bf09060e8c1d683b307f610e474e853315fe11644f2860107ea1804251930115a910e620c8ae287f711e414c8449029a064c57e4025958a02e421c8597004a12841fd93a315fd128625085be895b1bac9fa44a196b23a72012c597057e1a840b981e5054e206c012945907f500960b981e5004a02b42cb82bf10363dc41538299139e16fc16485330ee616340d4872101360294061855325fd10e656280b9087212842248afd185229c221ccac5017210e4250d31d07f510e62508ac4817302e457d41d3877a0eba05ccac5139e112414c84ad0872120c2df82c90c0214cc3ba87990172074c0a6912d08e60e8c1d683b315c611644f28ad50412128c6b683f584d24b0a0e9c4390b7e11241fa40b9939e0a6421c844902fe12d457f81d3029a44b436980b883a71bac0e991a90c7e2a245598a9f083a04ec52b44b5854e273c14c843905921dd43cc84830c0211249958c5d15c60eb40bb8a8914ae2acc8968b0304ba04ec22e80610b5a3ec41348afe895b2b1414c84ad08720b243b7909b15fa00bc53844ad958a10e4250d3110941128e54f860915dd128657e810715c5127e8d0880689330afc2b84199889211d486587c082cb059470e41918322066414944918a7e14c2054c5830fca02a2243c6a3222111e61598b0288a314cc29840a981521e4a225c0a9245510fe054848688730ac4544443782da14a2215c575072d0f4e2fc8c0507a5106e73683cb0101035e06b80ab230e487a0c4d09b0d3652148a78423031110660f284d2817302a41d68449177e321c4ae82b1221611840c385bf0eda12c484c86cd0d9615fc2be80b90be211e2200c53325f6030a1fec29d0c150fee1578ab287ef1c7c2d4860e875f1bac1d743f588d22a241588a711d3a30a41a78afd0b2a4ffa11fc065047d0fce328810e859b09a4368415b85660b3483c40e582b603942db43e7856244b21f0d2cb02250ebe8d485950ca24b2c032810f0a1a178a1c9c60909050e1e31f93a482cf059c7004219857a19ac10c43818982048a00ac46704fe1b8c296801486fb114c01586b886d307f493a4367a7aa4b343118269008a197434842f184d2496c0ee8629099e1a449fa806905e216242a58e7886c7197432980228673180462e42d3869e44d2168c3cd0bfd0a0e2c48282848f158c36042458cd60c2a112c34f07764eea10cc4690431084e84c82e4838f026c17540a98152228206cc3bb265902a605481c70672071c11280a9038e03644498415110d036645681c7048a036445982d1048e09144178213076e229a109c4610d3a0b4c6d7821285a3118434e82d105a60e8c1dd81e91b36084a123c5150a260c840f4824685cb1b3436585750c7e0b9218ec4eb0292145a122c24511710c5e28a8513077e07a41a0424581b2071c12288b2842711d410987bc85df0aac924831d05d50b5e076827885ab021413cc2eb04ef028c053801e848b0444456411d8d9e04720a4c4bf097a161a088c46908b61a7c37380ff2442487496581130c26187c0a4811108820f4c01080130b69071e06c88ad038e22cc15591290a6614642c989b30c4214049cf8973029a09120e3c8ad01b2071c459424585a20b5422383ab048a4b7a0e3c50105d620bc04d8461111a0b4416a8447075a0da4259847481b3036405481c7089222e4441882f053209e444c845f082622b44438277264a18048c29301086a22341d6831708ea229c3e286eb0eee47b4885887084ef0a64224869b05ae0b5440688190ed2) (ReplayFast.packedGroup 6 0x5960b283d907b63bd20b2d04b07ba3bc2067c047019d05660ac81651c7605747d845858b0a1a522d0c4cd06c515f68c4806d80da1022078c14301e2484221ec43d28d60a4a04cc01f097a02620dec363121a06f22b4c3b7075a2d6a2afc337065638fa2a3c7110f890b8e1d582e28a43119c8f644e1855e0ac44fa44df85660abc55e40e1876e0382214c08d072d109e22b810c8743099c2a9413d816e04f2122c46704890c8e1de84650a260c8c112439588a60d5401583ea872341ec8138fbb20fa3bdc3e78e5687030d3c1cb924502450bd617a8346848f0aa430f8246861b187c01142dd8d4205cc16e42dba7760d0c1c0834880c30a9c2d44007800e01844ea4007800e090632c9203054e3c5c167814b897a052a119c0f7081104c62ca83bf1871018600380610cb204c42044211a356052e21781048263001c0308659240603b425e8467054e04142178402813f07b46fe4061800e119c030812b1e62001c030809f02620bac050931103d204ac2049311025608ac22d8467054e04740908149276e10141e183cf09bd04ae07680e9097a0baa04fc00700c208ac22d8547265603b40f4809f0256019c9db84091c6a0f0c1a38149252104c62a88f670b0d027e22d82a7013e16842c383fb023a0b42095c4671c160e84331866706aa0fec0864061800e119c153806108aa060c08280a10a063cc2030c00708ce018409585210b2a025c0988ada812f0efc04b4131882a2bd2095c0070df244cc96c8acb0256084458984830a4e2bd2095c6f9000e44cc6a189e30df2001c96c9311051244cc23382a7025604c40f68ff682631be41c88c75029607b475d80f701f6109c03984bc82574b6437c913308ce0fc412086e3050e30240a581ed1f4e403c7738ff709c203dc1e18f1f061e03248718fea82270edc0984061800e0a9c08982570256148416d8acb00c208cc3e28777151e0ac4885857d05910186030857123520a1c60442db8da604aa144c3b7075a2b9a095c429000d044e089812b0da63c54119c47704470eb4574412ba6220e52089c12b0ae6044c84386f92056001c812826a8257001c153932b1d16157c1ca80610b2a15c48d4830d050e0a241568663021e04ac9b082230136180416d8e1509960e8c1df8411035e08cc63c4395891e2b9c1d683948abf001c153842900c216542b891a9061a0a1c1448663021e04ac9b0822301360b6c70a84cb07460efc0d78233157d10a637c92d903da400a089cbe118a618246204007800e116c15384290042480c78b85a88043116c32e8021022514a6131866e800f0a9c2d6800713b210a400393110abe275ca2b8e13138e27344e285291385157e00385690abe18fc5de88250eee38044eb4569800e271a2afcf170d56151a2a9c6930d22144c37a44a5894a4a922a3c2a713c616a2295c42f1d99144692c9195273d12967c6939e8853001c4ea40b1a8b602c41a3416582ca0562213d3cf1c5d0c9e1e6880e85f7142c28880228043194c33c8020835f11dc39180c680f300040d7402187f6161a003c021265601e400342d987160dca003c2d915da0eb456782a715f2001c54982b1162a09a425f82cd162e442c24187750c021e649ab8c5d08ee0c0c55e90ef14c20f6412e813b1f51001e5678a61162a09a425f82cd00fa2c5c55e8299055e09742b4848324ba2c44300853303ca4d5c9728007064d01e6010932b00f2111c224856303be2baa03cc02100f20b661e381830b5e155a03cc02100f211849958ac105b21eec84c8acb04d24f5416682fb15020ae41b286cb159218fc08785070d2a102407a802c85f7118403e8aab056e1b2c31f824b0a8d01e6159846100424cac2138269097e4f54166842900f205dc96d847515c22bac5428415076e14ac88540798f7642642528bbd0c7e0acc2308a9115ee2bac1b283ad161e134c0878add05f6141c20a82e10d2a411403c8fda885312fc159846100fa10a40bb92db08ea2b845578a53082a0edc01b852b95a22b9c3b6845da132134a214c7c50eee38042454427a65605ac3e28777084e38045894427a65605ac3dd9099177a18fc17580a1014a0e4e281840882d705dc5744021854e14ac01084430aa64c442af4021854e16b42958acf262214ac554829515f22c5457683ad0b820e4c549856905620f9c0f482c908ba109c214876f28ae520455e82c103e61c0c0b5831f03fe008407485b48b832be42e086090956515c55e45c184962bb41d68af90a962c5c0f485c1096a140a2e0c24b0b6a16f613685b784be29822dac45b0ee61dd4387879908ee105456f83730a8e0f3c32e80870226054c1a34545879a46aa295c2a70a56110c2a9852b0a8a4c4464045af8142140c1b9452ba62214ac2a282b308c22ba42428aa48a8b0a9c2a285ad88aa154e0c1810501421474281c0ed0a0515162a293110ac51516988852b0b5a092c2a28a9b05b21eec84c8bbd0c7e151e90182a71e2e46ac00f842f191915161598461052a064c2a28547075a154a2d6c5ad0a560acc2308393070a29f22d6c1b306c20e4a295c52b159516a608284bd814212f2296c55d0b1914ae54b852b26224e7c56083750c02111c16c8acd0f7a0a7479c452ba6222b0c2228461158214ac1d682d90a5a2b343dd82e321322a042d482b728ae2aaa2d4c6cb0c7e3c5c901824b097a))))) (q (q (q (ReplayFast.packedGroup 6 0xf6175809b161a001c5658a7709222ba2018c19505460e244f1800703d61164a088105014609dc281805105861be47738f1f0192037c39687fd01a603441ea803f006200f47f08e2f1e9e021474a42c3858627541d18007076e2b2453a8465069e0e5c15886b70c6e15d43b680ad08f50b0e1518459020a001c0f5833903be0b0c57a43398dee4afc14042c3a8220a8c22c81050146140c4f18acb0586105456d834f06e60eec04383cd05b50b0e23b87c50c5629da10dcaf3076e27320caca7d02fb05f4547821b1502190c54984610532112413489c10326112c546417d951e086c0ca8a8105320ce417886eb00122a1c544828b0f8a1ddc1bb8a7f02fa0b0a19cca8d15020a640038a8908be182c9958a84832b2a3c10d819504d22a04549864308922a045318c29151a112c4e0419594c62a040ca86eb00120e2419c82f1150d0ce622f82990892103c14584210f7a0abc84d82a314fe0ce45dd41958892190454683711852117c1578195151100261348255258e00242c4860286270e94228421b84362a3c25f8a9084372a3c189821a809b18a413492e503f24be442682a303ba496c02685192886140403f8ead0a850c4e5408a9114c60a9428c81df006a2a4c3218a8914fe502c786421b951e2a045488a63150e11143118a17282619044638a92832b0c4c53f409184c607d415282eb1096086c30680910329191e00381eb200513be1db84ee8c8327041db8a8c8bfb0a945bb41ff8bfa07fa238c6e90f710996132865b08e1183e4ee8b19168217145a245f1988e104c617458385ca0e222afcf8528520012291c3bd271602362c8834f06a2023402082f727e5137620a867a89630a5c9fc43f7856611241a68161081e0eb41fb444b88c2112474185bf1c02058430084b10eda0ecc84c86cd177a148c31f84dd0be2160c9a387e311ee112a102c2690c52081462e86970d2207e4a2843f78532117c1648e830b7e1db484c84b116f61b3432083f68aab0c8c1c444a98aea0892054c461055e0a64224925d058612a4a1184b10eda148c84c8bbd0be2191c054418183e60a6c3b781810eae519a0c0c69b0eda1dbc393909b0301093e073824e89d314f40b68188884f0c9421340138026003c0794325864a157c1964325864a0cc41998e42884f1ad4728437d972629ca18aca7317262a82141c1d7207504a6281818e80df1ba4141812900dd0b467e68e031e790a061528c27063501a637391d50a32188458e828104fe447c2a7806900461b7c274868c827b1a3c603411d857e119c08e86e50b461674213803b0ac20b4409e411d8556116c3318667023a04f40bd8561084d04de155845b220a04da037c2830dd20df4015855500de0112090c6e9062a04822c7c2830dd2183c8d386690b1d08e614c8259031208e22bbc2b30aed09ce3738272857b0af4a37468f975a2dca238c2bd221a200498f86e4885b0e9c5d943698dce4b3431182690aa211c43484273a23a196c8d28267086a10b42d1859d06d2008c30f868f0d7107860f08659001209cc13f868d242a1aea037c06f1d011a8e9e687c0835b141c03281ac8ccb1bac88e44e58316097c3a584e4865b411c837832d1ca507ee0b982bb03f50c162ac81b9060912e67148fdd065a3fe216ec2a705b9049625c81248c771124a42460f8dd20a0c31d8129891204a22c7c66500de011430741298b1e04a234cc3b7139511ee3a9919c86ef46941bb931f08f512ce14186e909661554868469587560f9a24ac6eb0b2e4e8c24a4689885a0c2a343c2bd0ae11a0e53d86b7152519fe3008bba8cf70ec423b467785662bb2122d133048a1be2339c2af155d080e14c860a81f3080c07c4671875a0662336c2bb22d107f600081fc8cab1ba42904615876e0c44017452d888e185227dcb170f8229ea15acb0f0f8229d2098c53b0a7e29e204cc3c70b2a119409890950569014e02980988227044c27d4253854a094a0d8c43b036111c6373847086cf1bb41b3428b881e0a2a178c6eb05e10b5e07482d686a31a8c1a841d584d20752154c2a90a5911e69838478804b1a9c012464f800e0e2212ac6eb04a90da632a836887af0a5c1eb41b1886206c2139c6e704e51936154855d0d81192e1588a848c8b0ac4547464385620acc54945ff85622a32090c6e905060a9431d803b085e1aec2aa8045024217fa15ac465056a100a31dc2a500761af20dec66103790e6e046839a8c6b0ac4308462b8eee1ada313c53b0b7d186637380088c2b06643e08541084a385a308c5410b7d183e152862d0d75058622481608c074f543138022826f04dc02482ea8087010c17545fb88ca178c78845f98d0210220fec17303f917be6c1910082eb05d47eb4517a8ae43ba275c1631e9d0b8e22382e2842f15ec10b44db921a136a1fdc6a5283d08fe86b823e803b1a7c90e845b00390fa61f48408864f13ac28b42938382399200ec01d07f508fe07b8409064e0dca027c0f5009e140a0fec143052607f40a2823e8b530f1c2d491aa8bc71a7c2298eaa8b8316b4877435f8d420d7a275c4eb081116d621691e88b5f119c35f44c186920d0c26091568a3f11941a48343277e47c2246c48d0a3d16b6077827c87d30f343374047808e0fa21aac355241d16a604183ea835b51740d645a18d2e033e1a080cf06910f6634a85a10d2d) (ReplayFast.packedGroup 6 0xe8c28f85a48077004c0148257071200ec02482070f710126565826d0eea1e641458af480770bac12b803b057e11c4a21862f04a607bc1f7828d03f2012c1bf84c7230e022a01dc3891ada00ec3e287771ad500ee22f847308ee158c1d1938c8053004c228802901ee098c01d851d017100ee58a8acb157212bc58940298026114437982630052278c07b826316262b2c53b89d5261e2ba4a088081047e0b62014c0b91ada00a2016c2bf0ae24b62014c45f019211cc3e2877719362b2a009c0290092004c175853503f200b4910921d042a01140dc81268027004c014c03b009203f4079802905d6116c16b86f703de14d4140863d050e0a3403f936280530a8c0f780c48027012407e801303be00b42fe81e905d6488490e85350c5a186c10a8045050e0a3402f807703b605542ec943f026a126c014902680ef13b403b834714a1004e07982a3018a004ca0c828703f207dc27380b30c5a017a079c2a303ea069417540b3802603cca0c828d087501c6182910680930434151803b0de603f403881ef018a03b40598175220e122427884ed073639e40998049068e504408283c3187102ce07e82a3021a01c40f780c501da00ec27e85eb0c1e27ac059941b033d02ce143828d051e0ffc05981a30ad206dc23a40c58026506414381f708ad01c607e803b0de60434151807101da03142cc846503820714093815909861c242ef8a2a838305d40e79106837313b40afc15f052638ea0afc15f289e3d820afc15f03823e420dbc7c50eee326a062c0fd00e203142ab941b08aa4a94147804b0a06024c75540c5807604344f580fd00e203b437982a303a216640cf8287051a0a3c0fc81c503c602cc0d180c52862177c2e991bb036e0e440df85090935031605684fd0bd607c43f593bb07460efc0628b51089606e20f8c6f3281e19bc161943f00ee2d420e2c465038a0e2c1ce41d1807601c437982a30b3211940cf828d0a5e0a1c2cc81db039f13b49c58e190bc9067e23292e518122fd42fa840280e303f401d86f3021a0a8c0099419050e0a340fb845701e601c421d83930b8e173499f819f16a104360fa82bb05464b9429a941b280a07c43198105181219b4a3481d1039e4f2a01dc35708a20afc175845b01fa14d414681f903ee043401d81ef087604840794457802603cca0c8e3500e21e0a228c49925ad10ee71a943686af0a8c0fa81a505d64c740fa858f283610ea086cc8b0077168c2ce80b700760d5c086440da83204cc206444ba4924b0a21dc2a30a6a3024344810487ff07bc88043e9888a0a2c1e2923e87bb1af42ea86c082bb3e94716815d20090e7e22f8388868b137ca04430589e61022084c2bf0d9e198c08440d9869e03620dac0b3016a06d20e6c301039a089210ec1f50cda000410e421f8ab20c140dc821f06890426084936280533eec83b80030052395a05fd161017d0e6e80384eb1c5d068ea0881a2872705647568126836b0bac0da853486ef0fa420243678d4211a41cf436395e600bc5374355956e00bc533403d95922b0c01e8ace8673111c0c283ad13a9085e232938a82631c3401740df89a62b42018cb0f13ae0d8458b400982da127c01740058712001401881950262037c004821685870c24110400986ce002400389f70ede1dd484d8799170605dc27d40df842e0d9c06f421780122bb4230836715d62b0415892f90c9e2b844fb834d082a1db422e8ad0826306540188005159604c40038ae90c6a29da098cb1303be158c09082b1000e0bac04d939514ee502429887750a661e642c381850c5a186c1d1839a81bf2b3400389f9138d025604d82d2800b0e24018800500620254069c465280102564f1834f077a11941518459282204140518277072e140c2c88637080a034471a83cd0a51019e1a783bd08ca1a7c15285fd0ab6115c95d8ee127fa00b4a06804b0c360254033808f003d0146537841514d500161918005069e0ef423282a308b25034134810504ee38d431b403fa5b611dc4ec83b315bd00263758008806300c41c4403d888a085a018c031032a00f4564803f15ce111c00389d314ea0eb48e082970ed62c3ca098b10807f00c4151845900a2278c13480df020a0c0471a8276807b00c40ca803d01a600fc13492f9000e07ac09882c313ee1db43b7909921360d94167c4fb15d904c62b783c30b4a292c7f88edf1fda3f6409883db15c10b0e32c82a327aa0b3c47d842f0876048c0829395241d076623a92df0d3100fe1348623007e0a9425f81d508b6161c264810500fe15b49ca919906a9037e13489e3000a0d3c23282a308b25044068800703d6110408286590cc20ffc13b86f51fd63c7c07e8e35241e3b9c7eb93770c6e46444fe8fa70266135c93f40d380a2034c37a834f08ca09a44f1800703d627dc6c28fd705461164068876d0882041431f866107fe426413b8bbd01fa3c7c03585791579034e32c80d185461164a08810501460e4a064c449088a2bda01ec031007a0652028c2a50c4616c42b0854f06c60b5c204403f8dce4b1a01ec007138e29a41db92f9158611141b08acf28262b3430a91c10a7a0a7c20a8ac1213e12a455f4031832a0e2400381eb006200f42b786f9201a191c6c28ee703b200fc2ab92a5009602ac049947c807f1c945898acb22160ac4741876f07ba1d2c537843715c1)) (q (ReplayFast.packedGroup 6 0x5024543876d0eea42643cc8bbd092e0f9431f857502f606d41c4807f08262ac4569826705760eec981824f041609dc0bc41b58d3e0d3c22c846505ae4c4c2208063079a0c320d2c0ff0a2a140400281a3026e111446381a515be0eec001811714c1069607f85150a0202bc22288c7162200140d184150b6e123a057c297015e27644e682b3088a502421088c70eda103c1d190990b05068e5518a9d138613bc554419f8f7a426c5529081162506162098ada82eb11140b3c8c7162902fe28a829702ce11240648b1704120acc56e80bf0591059e46384750f8a1ddc2de415984b6519a0a7c005005e1ab41b18609154504ce588802f162d039e0738f5a824f1914164412195462aa41b2819481cb0abc07285fe823b099c07580fc822b29940ca84bb154d043654c8413153d04263de87c521361ddc01786b70d062a440348a8e8207490c07f81e081e7097c5b840e5961a2c3c1398ab681af09cc55740d184ce4c0c15d824f003d033e1e383950bc5030e1d581c8817f1dd42098bb4817300145c7847e811b0acc1b7407f9e1a0b2c1c6403d877e4eda012c6f70d7a434426285fa80272c3c1d58aea80130ecc1d289ca800b0804009800508be02e40048443089200947438a790e4a03245c2884d05e22b745668413011500960048445088602e41008013000a0fc40be80250e4a032415181050c524b4492d8eb5040a0de437a808d072d009608186ed007a0bac0ea804d013604540128ac2807b01345374009817e080405c82690026001422f817d007a504c03f8413081e030c0ee855705e2045404d8025159a002456440c3958627345698af705623a0c2e28601095a2bca03fc16d08e61ef43e2874b21361ddc35b8acd053e18c43e086011582088422c82a3230500f61008013017e02e4134800508be05f401e82a300fe11cc145942f0826030c5618af915a62bdc1588b7b1d06144c1c3407f8f761ef43e2909921361ddc35b8acd159e18c4786860118ba2aaa01ec0bf01720804009800502fa01fc1758f2903aa026c08a80251586103c01e40c387e2103c0388af915ee0d8c29e857b05720a7c07240bf81720804009800508be05f44df8a69056202fc53d941314f20a642108193081e29d41788a6e817f0804009817d14d226fc05c800506c229d41fb8f2914f102e61008013000a117c0be80bf0186155c04d8a7716262754565816d08920a7c4048009056202e489640c3817e510c299801302fa155c04d8a770a622b2a05fc0cf0402004c002817d14ee0fc46b6845f08e61f143bb86b71595009635b8ed90961004e012942f002502e65748b0d076602a61048ada811702cc24e89d707ca2c3a03fc5930099019e55d8b171e1a2c02014c2af15750096009807f01720094014808b00ce0e24054828b15ee2ac499184af15f102a605c93230151019e012808b052e00a4009807f019202e41518067017e00ec061876f1396426c5c140c3868a1dbc84d80c3118e0b3a061c3b3075a030c56840a989be0dba045c029004a004c03f80b914f229bc533808b07120a2c3dd90991e1a4c8c53d408b8172299c43385ab0366019c53d80a904ba2922014c025002601fc06480b90052022c1c4845f01660a2c10d847481671ef43e2909b0eee502415783551575022e00980b900fe009401480c904d24f54033808b0dea02cc1a2876f0eea426c3cc847508c20b3a014ca79137e299c53a83b7055e059c8978a7b00ce29c2012c013017200945618aab138e00a4562828b0f7642647869323159d00a6009807f159a29a401480bf0ce22b02012c01300fe29a456689c71592171422f80290049033e2228af4818b1bac8f640bfa7aa02e413489e30546504422c9419020a0a1c146827701da38d407e80bf2725030e289859908ca0c8c1df80d7145502fe03581e30b9643b402f40b9854607d415d80bf18b9022e4f182a328221164a0c810503de022a059c3a30ade16942cf82fb0b41022e143828d014609dc28193e901f901fe22d82eb03aa4a5c613407195e6103c57e406784d24f5432c814f0b46167405b860328621a4a01fc467061614842cb85e70a1e0422016c02d159100ee26f82c8805b2afc1918ac08027004c016803b288618bc38e861c8077004c01682a500760bac07d81a5007e0a1c14681f903ee4e4c0f7815509ce18b402f81e300d6510413b80cf0bb2178490e403f808606d201dc1f504c650e2016cacb13aa00ec151801300ea01c4136876f0ee6426c390802d0aae03ec04d8f7d018e180423683ad07660edc9928add161e0824575402d80260a8c038826d0ede426c6b68b1300ce2eeca0880d1005a180407d840d18ba123201dc2a3002601c4247826d0eea1e6423b83b300fe107c22f80b9007603d428e403b93c609b43ba8799007650440168081060200fa03fc473093a1c940648b0f00ef082456e407184ae350c0fa943880cf2ba45898acb14ee012698789d48077032413687750f3200b419c92db15d900a60169242802700a401d81df0026098c12b804900ce2b2c26f826d0eda1dd484c879915ea11140c28b15074611ac17240679596077c13687750f320ce423b83a315ea111496d803f15da089403384c08093004c014803b05d6026c07b826304ae0afc08e8121003207bc0388049159609b43b9872113aa030c056920a8093) (q (ReplayFast.packedGroup 6 0xe8c1dd85f108ed025661f858107c901461458a150a022872017c02d005e034c028405788ce01dc350939f254a39bc8ff82f9232a0d4c0944051871200b401780770f7a426c0128005152e2b3414d807108921ab45618acb0c02181410486eb07de2afc8cd84131f1e3bec08b811f024900be3de909b004a0144564802f15990146028802d004a0b5c26c8aca80a300941c4845f00a2015c56485c51599015e012802d01fe2b2a028c7bd213600b40128a1b005e287c07f8a1c805b00945348005004a490c02889c700ae02542d58359152e2b34224847507662afc1048ac3159601c40168388812b1ef484d8459152e2b3422490810c6204cc56140699882082461785f105cd015e0288515004a2b2a028c051004a2b2456592430b8a2b341db8acf0a022b0c22283611502015c1c48069055a0adc55582670cc203c4127827880d314045618445047a15d40bd81b480af490c2808ac3088a11d43df870f0f7642641c780690c3e184c05e817b05d6015c05380a301a101a613392210b0e054c2b0854f00ae1a4a028c9c7004b01440128a7680a3014405c806901520f540128a79089203242af8a7108be127423a8413017e0252064c02500a202e40348a79000a29943e2877722160e345318a67027e4c7205cc02514ee02e40548051004a14040028b8f14f629e423082b3089211d40c983b314ea02fe1048a6a8173009453b8051004a14043e2877714f6380453c4051804a014405c8a6f05160e2453b827b23fe29ac26e8a7481731f143bb87bd213600145328a6f052a42040e58a7914c6429c53b40518152009405c800514ca29bc53d8295088a0a2c23082b325b6064c1c4805114ee0c8c53a40b9815200943de909b000a29945378a7b14ee0a54222908108c20acc0c98a790a2a29d2054c025137d022e2348351069e0aac23e84a280ef0aac2824071867a0a2a012c005004a01c403b89d5011617242ca80ad0152085c1c440a988b2117c0598b1301720ecc05440b9889211d43de87bf21361c84200863a81170014012807100ee0a5c37c90d703d6022c1c4855f019215cc8088b13029e149c40c862b150d022e002802500e201dc37c90d713aa117c05c8095162617142ff912e80ef1bcc4ea80770116157c064857302ce0ecc57a8b130a4e061c241901115be0734321408b93aa0e2404583b3015202ce0cf828a8117059c2248b1280ef275403b855f0192022c0b34077829a01dc045c3b7161901de08c8161162501c61a7807700e20ef44d2407180ee04340388025012a022c1c4855f25b2032457b8af309762a1a04ac46907460edc1d98af3012a2b62045c45f00ee01c4012808b0892171489784750bfe4c74059408b88be01dc234810d004a2bdc045841315ba0eec04ac0d92602509c2cd9094811700940868af7161e01dc361847701164c740844077821a01c401280770abe2bdc57c81ab0b8a058457983b306462b4a03bc10d012a01c401284590712053409180bf076601dc224813104122b7c0c381338c020fac21a852282632b4c57c807f16f6061c558863f0c020e8203bc07715ed048e09183b707662c3c5798b1115b2112436b818682470a5c08c82b302c201fca048b0f15ee2aec3b6877502b6099c07390990f322a445de84770c7e104c9818add04ee0b4a08ccb1106e22c5a086c09500e2009422c83d5021a04641b391ff264617243758c0522b646a208cc445052e0454191812307662b7c08c8adc824711144638b1715be420420a8310822b11141c4814d0516103c21087bd0566426c8408b16821b111404a8071004a043405c838925b209ec09183b3082a0452091cad915ba12ec541411588ee16b405940b9888a0f5414b845f0516103c3de80b30172426c98e814f1521043622286f5021a04541db8b0f162204663048186822b231c5888b17185204c426f84f705210436222829707120534145840f0f7a108484d82b3026502560388025000a2a9c04a8a9d0abe0e2422f85c515460ef41048a99021a0ecc1a690730dd62aa204ac005154e11241ea8095022a2aa48ff93230712065422f840f017104560b0834d0766103c2aa8a98812b2a9c2248aa30346171408a91f3073d01c60128297000a270c4eb844900e227342af838908be04644ec8469012a274c104866526462724270841308410256224802f185210cc40a827513921d3404a8806823300144e1802513ae01c44e6855f071211241598c2913a608244e48413069901c684088190eee0cfc4de402b8b32106a012c00500e2275401283a3076e0ecc0158b0d015302a457a402b8556116458683d5069e156c9fe89e50c020b7c26585fb071235b41f44025954a2754155834f052e05d401284690a0a2bd42af847d06a208c41c48123024e0e5c3ba8b0d07761e640c283e4804b0aac1a78459004a0ef42ad93fd13ca132c2fd8389162a2bd4159820905920614607402585560d3c22c86f7004a48749108389029a153c5868b1515ea056c03f826100562a3c55c82eb01ce0dec08c417582ea11641b382ab0a0a11a41ea869f069e2c340bc8d6d082a50341e68adb05aa0eec16d4179891e02be12f8a5c80e30a5c00280ff0a2a14040d180af02f211140d283a3076e2c4423082b3281210843b6821300e105e607f85150a0202bc1a7829715e606ac57c82b302b6) (ReplayFast.packedGroup 6 0x1ddc057826c82534c440124127800e0092092c025000e049415382dd25ae01de15f859701fe01dc7c0412595962c4c01280070712191498889d50247138c574411fa6222802089c45f022611d208cc64f004904564e387bd0e9610dc53482cd022901061de859523524b2c2f48651008104568d492cb07e5043603b8170821301d4a1f41038a260f04176834081ff079440d40f195ee0a2c58040e5951a182c54240df95c2182c57940d98a76096480540bf8a1602fa06bc40f07d1013625f804c81330efc04c401d854e007203bcbf100ed034e0008190819b05fc01240c9819a07fa059c28d0bdd025e22a8510811b119404b4077851a090a016c593062d0096012802d159500960168a69005a01dc012808d075a271a046c52d013a271a012c025005a2b32024c45f1589009603b8447005a009400280b307120dd40f4808d0dda43e402a8a170642040c299850704aa180413382eb013602fc06483a5062611d45ed8b3d18221ef43ab80488193284c6068c3317b22cec024854702ed02fe32e8584811b009401680770222071c0029243088e2a5c564853f011a0762059c077005a02cc2c986ed21f214cc22f89c7158602741d6840f06262afc1df90728167117c1558077005a0094059862122520bac1f7853301360b7c22389c715920eb41b581d88167001403b802d152e271c5618ac9013a0a2c29f808d8f7a1d2c0c58a4e80ef00b40128ac080df015419080f72625012614d811702b100b60168a77005a0094536804908c2117c53d8389022247fc8f98a7914ea298c1588106809300b40128a6d137e0eb40028a65052a111c23a87c50eee0e340e58a6714c6072453d90a721e229e43058a74805b01dc0378049000a00b403b806f154a0aac22d8447011a02741d688c7016602fc3b787750f2a1e6423a842506da14cc86886e9067102fe14b833f024e195453040b380ee0234250806f161902364ea806f80ee00b4012806f011a02cc19f8779137902ce3b7877521361e643e08b83016605dc8ff8b16811b00b4046931300aa00b403b802500de03240468005026e07bc05f811716e217e47a740c984ae097c19080bf937a128452d408d800a04dc012802d00ee01bc077808d01ee0dd419081e903de3f2c5b88fc51dba0f6c52a408d84be0964526406f888e00144e184a1075a01bc55188c70dda07845544077805a0094002808d0e4a2a6c57580bf273e01dc300856709562aba05fca9b15c218240c3848315da192c18c867281531864373863c811b00b4012808d15d1025605580930bf50236088807706ea158a03bc9cb052e19dc576940908c2231c3b681930012426406f8ae6805b00b4054808d00930124589406f954e4c3c4e1405185622a42016c02d0712117c175809b055602a4223808d08aa01440028aa500de02fc06486e9243a14cc2988077075a2702037c6a7044e01bc05c87c50eee0252064cc1d017f0a5c05c87bd0f8a1d2c3bb9409071a09d44e28439156d02e622f92df161902a60128ae9011b0e24028802d005e0094392829708be02a404680b9261e18d44e040b993ae2a441d683e6811b0014028802d08be02a4046802f264602cc1fe930f13a502ce58784a113ad02360178297154e182c0468aa28153117c028802d005e0094392829715d602a43258c29084216fc8968ae7082614cc1d186eb15a2144c0f385ec81530144016802f004a2bac22f89cb0b8a4c8c573402f85561462016c389000a0094028802f15d235b42b1845f08e61ef43e2909b0eee00b405480b315ed02a6002845b05562a941c680958d6e27545478ab92812128425980e4805f00940288005005e0e240128563000a117c0888095075a270c051c9cd00e2275a04ac47503321ef43e289d721361ddca0484a1056a0ab4964408d954e4c8c31a819481172c3c5798071154501de14b8475225a1ef413a82b10e96063404e89c0805f2a6c5718ae1005e0a2c3e287770d6e0e3406b8a8480a30094028838900ee022c04682b328121dd43cc816a811b2bb4223808c8117022c15994090eda1dcc3ba90990e1e1e647868bbd02ee0ba431f8aaf15a2099c04a872515d63a242a940958556164c31092a715ce1a4c1db815281172bb498784a1162e164c588407780a200940028389029a158c0458aed00ee02361d681668117158c14b82b3118e10841d6883480ef158c1c4814d052e2bb45548af9013a12841d6828b022a2c4489687bd21f209d480b4051829a014401289cb13b20acc4ea80770b2618444eb407793a6023496f40518712053414b805080d3099c37680550a0e197a028c025060e27644e682b3094d00be54d8ae100e22baa016c7c1177614e454d4025805a0094534402d805a0144069802d00a201dc0178025071201a4104808b05d22afa045c45f143e284c224841308e501a61c4828b08b22854034846906ce17242ca86eb26460f4c36e405180a2157c012802d00a2119c01786a108b20d3c1b383cd011650341dd82db0702028c043408b95922b0c26e8abe80a300bc0168025000a0e2422f828b00a2022c174809508d202e498080d90152437a05ccc2d0b8a30c2054c34f260203641dd862521760e5a04ac7cb07be30fa045ca1b143e2854234837108660e8c509930101b21cbca134051805e0e24145802d004a014407f80950116)))) (q (q (ReplayFast.packedGroup 6 0xc7c03080bd028602d40b84029801a2762004c55d045e1932003c00700522a444e0800d152604a45408009150900a60128007005214945474009875a0582003c035057211840048029004a193c003844900ce11540948059005e442c24181610eda18041d1909907d63ad43668435085500be01282a7268a026c09482b915820eb40bb8c3b0f7e19243908aab018e039c03a802e80cf001c012864f0da6118434e806700ee0a2c3e2877722160a2c3de909b0f764264038840f078a112401282a7001a0e3c5608a9704ce41a430086ad229a035c138835a80ef2b840bb87c50eee442c5614067857201660918aca800f009432782b9000e04a402c872515d62b3458983ad187607243248aa7109a2aea02cc59301822a9408982b908c22ba42428aca800f00943698025054e001c32782b908c21a74006856300b22c4c57b80f1172a2bac1e287bb075a42640338267159a10840e48271154e1da462e8e9b0c02185c18480d70b160b841ae8add021206ba02cc2b90c9e158c00384610d3a116c29284ff0c9a2b2c5748d6d15ea180421092db075a0f1406b8271052a1eec3b4835d154a15fc0d7403580120034012864f02522bb456783ad0c8644bc01280290b5600342a58b14801304a4014800d13b20ae402089cd138e009401a89d70892275402c89c7004a060c00689d9005246141f78eb5086a0f2402889c905fe00242868bf280a30efc179842880830094327800d13b200d44eb844913aa0a9c145840f00e21ef479689c32136192413489c520d219fc4e340358a4a2752018c3ad039100be08e84bc805304a4018800d162200a45468ae702ee1f143bb802f161e442c564402f806200345888ae7161a00a40bb87c50eee009454684bf154600bc5644031825201040068127029a00a40288aed152601dc22392df0f8a1ddc018800d006a2af45308037159d0146028836101161c92028c195150a111c0288a808117114c00680e10a660aac894831a80ef00345548aed088e01445674041801a049c0a680290ac607643dd87c521321ddc020817d06c201dc018c03122162b3a03bc00d0052158c093814d03b21eec84c87c50eee01040be8361000b001400684bf1629010600681210ac601440209079150101460068643070901060068a93159e00be14a81ca805300344e989c113b20b8c09489ca801b0104014849900820014995800d032a01dc1588041000a193c014805108920a64045802f0245022e03b8051053211240208005005200bc4ea405180ee0104002800700520144045930705e22aec07887c50eee02ba045c22b162501de0208005265600340ca8041000a193c22f802900ee112456586eb05e204c408a8ac080ef0104002802915964c1c566405180821a1c0144041808200940148495000e0a9c03b82dc80930a9c25e90b480830094024864f005200340ca8051008202b4009808a815b00a400680491412112414c802e808300340ca80250c9e0124028802900821b4c045c2b1154e138c54d4049845600a6024800500521a8416e8f79011600140b982bf08a2435c7c085a7059a09a432b867926c608840ce81be8117012400280290d420afc9b482dd000e0a841b484b50102022a024c00d154600940248051001a193c22f931101232a6c1018aa6809300a4853804881173e042d3810c80a3003454b4029801a00a4012864f0122022c995800d00520654012864f012202b4028808b08be0ac43928289225e11d43e2877708d2099424540af806e297a056c45f0562274c4eb84490532189c89685bf0842272c1d183b10a66103c1a789c9265a2732048c02507c20146006819500520ac4012864f00a2022c4ea809126560a22048c0250c9e44bc589408b832a0ac44e18aa709262a8a028c02500924cac02480250c9e00a40288091036d014605c8ae8809300345524041801a281a014c0290232117c020800d004a047c56489c7076e11d43df870f0f7a426c3dd875315962a5c1348195159a2b04305853b01c609bc35485bb0aea180427b8469057a4b94110938927022aac0f68a4f050e04ec11484f928a63e8c0568abf12464a5c8c68086808304445654029801a2a5c99580248027074c009400d801a0092009c6eb26460102006c0290892004c0068295015e00be327845f0dd631641d782ad011500a60128013015e0124017800d052a4c4424a864f00a2117c39289d707722baa009c025000e0e2422f8049262202bc017800d052a0804009844900520a2423a87bd0f8a426c3bb86ad039618040729185263a032416e402993a60ff44e54013800e0e2422f8049262202bc017800d052a2c3c009872513ae0f9c0c98a91263a00a2024c127015e003414a80490712117c01286eb18b20ab408886d3075e3a2c045c3a32259012601283892622117c0068295009201c406f4049815e0444745845f001a0a541008049263a00a44eb819301150126745845f00a2022c0c98a350d2a280a006c127071204940248455004a0a9c0828ac9015e1bac1d791a925960efc55f8651001a104c08783f51df618940cd9087041a3e3a024c049015e0494017802526222b341fe8ac0824b02bc08881248263049c1c4828b08ea28541d68c34824b049c1c48acd00e22b0a057c129024a2b2c012822b015e044e2238ae8815f049c1c481130f8a) (ReplayFast.packedGroup 6 0x16402680f501d24c4425e91ff25b20f0c04f8001140a27fc50c8031148501660048389004a196478b4051800204d40808b4c805f00040158025054e00241c4805102e60164017866100c200341c181e501ba01962c680490352029403280e9236d01960f282870165018600086610c7e05cc00780ed010a02c4039813900c20e0c0f280dd035101860008a0514321074508405980a200241c491f3004901460048389004a0a9c028805900c203bc07a80e9058212f4082843100a600bc0de805b05e901860048389004a016401bc373085e00da017c009005e0e2201ac001140a00d4521405981da021428b807280a300241c4824100490136203852b006f0f3c030402f9e2e0a9c8d59203029500ae0048389004a04ac0108408802711342084009800200dc0008aa1000200ac0128007005e0a74004800d0026013420c935d156a29cc12c83ed00be15dc578860116163dec21a80c4809b01349918001156a29cc57286a3161501360008495009a2c2a009c0010d4e00240d9838300264d74028889d160a2ad453981f304b20e3429e83ed00be1db43b9823915e2180430386050eb61c3c0b783ef230a4c0417b843507922b5c05b83b5223216e42dd863f09aa13e411b8235087e036c8e14051a622004e000829d26ba2c1455a801315c900ae000802504ce0024003802f07e2019487889af005610645398a5906fa097c1f68af1227e03cc7b085d700a100ae0008009000e0194017800d005629cc572805904be2962032c001001200bc353800d263a0e0a02fc29d058a1044211818080b3150404e83d70f8101460738103077a3a9c05382770176047201dc541013a3a4a017c0011612000401780070076013603f8ab4805f001c0128267005e04dc034800114e607bc0798a58805f002422d802f004900ee00080251612000400490a7161500be123802e8013002401d8041800200de01b89d0807700045504037800205a201ad081147100c600082b1053a28fc5178a110027113c06c4009800200940188a8b000e274473a8035001200dc53991c115ca004c585807f156a039c133816d22162dec3b7863f031214cc753827701d604740358250806f000454589d11cea0a9c988934515ca026c885844f0ee63a0c3908601230a0fbc75a84350792014456b83a9018e01ec52c4035800e00240008e7515162c14000910b020e1dbc572931109d229ca018c007001200b60008e7500532f7c578402580022c1a011c11b148100760008c4c80130004011801d0012001c5e48e75178e145487c8525178214cc5c3809d09ca2c8a011c00113fe00760008b0900020024003800d160e14542c990f90a4a2b94578853314e6027487e802d0e9e06ec56b400d80022742004c00900022c22004c00900022a2a004c001000e0a54004846302b62c12004c0011616274408d86e7160d001e0008ac6800b0d3c9134001804600940029311003a046406680090e4a003400080070b5600a41d683f715d500a62d582b3187619241fb8aba800f1c94159845f051230ec23a86490f7a2aec5578ab7213612da000c00d003a046400380250012117c0b982a7019a0004553809107ed003600e8119004a0024392807f001a00c4557400d800e00ac14481c880130094014800d0012111c2b180c115350026012800d0a4a0024014801d0566088c01a400d801200a400e82b3004a00341448035088e158c54d804d07f100d601281191876192455c84bf1529002622d869f000e00941538f79001100a600e82b30232117c003802500fe00a45578ab9088e11e41c28ab68053080422d8025054e001c004c00900690076094801c8003098c74d80010cd9007600e8029023200dc0068ac1071e446c0bb4037804a00ac0034029800e009401b811908be05cc153800d051211d45648ac1159a1eec3de83fd0a76426484d8a97229a0e3c1318601043900760129311000e009401b845b054e00ec0cb864d05522b0426680a1075a00a400e403b806e0a2401a801c806f111c560401d8232117c00684750f7642641c74005804a0034002931115d9001608c845f000e00940b982a70046003422383ad08ea1ef43e2909b0eee2b3c0028b170c764c9425b85330c022c442c681e5014205040d4801d15523de455e803714c100760038025054e0464006838d00e22af457c8029099e0fba002c00d004a00142928b14800b00340038119088e117c01183ad08ea2b3c3e28777000a2aa414a801d007500d600e800680570a9c015402982e60aec243805f0051007622d8025005e091c00e402b84961664014c1e502e60aec24380ff028a07f403281a8803b00940b9800d057600bc24486f70039008e4ea8007004a04640b9845f004600d401489c70566270c4eb932b00fa112414c89cb138a182c32489d31876079402083a326ce273401592e8806b009401184bf1385008e01480230232271c159807f006a04a470989c5004a0a9c9a280a1030604a422a800702e60aec07380d100c218fc08e8c3b27d202140f285a4806b028c08c40238402001c01282a7023211e422d8247262200a44e3807f006a18849a2818322520fbc05091850aa24adc0d091eb07960f2401182fb010e01840a3811d09ae276a01ac119004a001c9888029060e01fc0178a0d01862ada017c45b02e60a9c15d81fb090e)) (q (ReplayFast.packedGroup 6 0x437b801d006e26bc163876f0ee61d2c3ab87210046016c00f83a30bc2009625c80c7066e0cbc7ed402380022e845f5824d1699004e7b39251000a03ec0098039068d007e2138325003e0cb4194904e803f0cd40654013800a002411983888017001407b8009071209f413540058056002c00f80f5000a00241c4801300434e7c952919508110056010801480270004013400b8002001400483890de6002c10c8c208017001437986f9003e00241c48023001611541e3804700ae1292005c001000a1be42b981d70016000400f80050ae6075c00483890de6119c37c800f205e004c333866b272228f47d78f5d02ae2dca009c001061631346528c971cea004a011c009071200143798467003e03d4007830f0046025c8e9402380021bcc36186f90b5615cc0eb902b005a06cc2cb9037090247143f3401f800200241c4804d000200241c4800f000a007c00b8025004615cc1428248804b0004012902d1c76269c818401588ce1a842b98455078e4a941f184cb002a06c2012c0010b5640b401280278ae60a0a012c00120620c3c1ea92a5082e466c3d7815f0475008e9cf8282804302642b9401f8002001400483890cea1be43798021003e170c2ee8023273e00ba011c4670ae60a1495283e30dca09fc0d84021800a1bcc37c8009071203f4077801f0b9e176c2e185dd0a1200fc046401f8002002400780050df21bcc07e838908ce007c9cf81d7205638e481780311dda06cc18591651e863eba00fc009071200142b984550b51002e2ee8fd2800b00ac00582eb00860014910921d098a003c22d80090712005c29b8094802f0004011400b800a002c00b801f02aa3f5a00fd22100120e2490e82eb0d8e4a9492880fd01d203bc2fb80ed001e04dc155869f003e176402881c321c1007e007813708de009200dc027031e17ea00bc005243a002c2a482ab08b600241c480170a1201140138544802f001490e800b002e17641a44017801e04dc00d400b8002008c002c02b000a052400483890016173c2c3801701ea006495286c50811006631c83cd0be6202a00bc00502920aac0048389002e0064177934501fa012c16b82fe8033005c002800b00120e249528020802f001400580090712142400b80fd05ae033c0f44017801600142ed83428017003c0f7800907121bdc23380050016052418e83271ed60b5c0f4400b80120e249528fc500023f2c76e83db15e1001601580170016010c22d869f00120e2400c82ef078e0014252401980921ba400b800b05d603d4021800f00120e24952801f0b9617842eb84e72396494404492bd03ce00640b885b521260dda024c0170016010c00483890dee0124177822d0949007e7e58fcd1f8a0cac029401780160bac07a80430556116c007800907120214027833b0812005c047934c802f02ac00f82ed07a2005a027c00b01ea013c0158009071201642e585e1276d0186000831480b700043ab874b140a27bc12689e680b30024187805380023f2c7e68fc51dba1edc1ed90be809f00ac17582ab08b600241c486f708ce01242028f31079a005a024c00f03de0122005c001001e04dc155845b00120e2400583c7268a4a9407e804b01de0b5c2818c21094a024c1af86f70692178400dcf3d1c3e3f340b1801a8017000400483890016013661080ef01f9002e0048389001607a416b80fc80170d1c005804d0bc2013c0008ad6809f109c1929029065e4062026c00f068e04dc10f80248017003c09b81ef0002002c27a8024806f0004a454031805600b2017c1d71fa500b60f38fd28057000409e400380022e5c50c8bdd167e30dc08b83a9000500960008c2b17422fac0798b4c8043173c0a4858724a2146a00dc00116e500460168b08801f00040048389004a0a9c007801100361964010800d070603742c680a50142140c23293db0101006e007800907120a9c036801b01d212f4108401b80120e24036804c802300040078025054e00241c48e0f180a004432c80210cc20034160838301ba006c076939b231201e426d401b800200241c480250022198400780210cb200341c182a7180a0b040de86d301ba2434707851d00360bf49d580fd00b61a0433e946501a6134200dc3731c36458c21e4011854e00241c4800f0afa0842007c001004a0a9c0048389005600c40088661001a0e0c06e800f003605cc0f2806480370004007802b006200241c480250022198415382c102a2006c07b80f501d212f40de9345020a016c218800700a604b460d8b75166a2c8c596820f16c9006e0078009006e0e22007c001004a00241c48011005600c4006838301ba194c15380ed001e05cc0f281ad00361a04a3d401b80020e0ca1580fc801f00241c480ed0022003c07d877d00e5003e0008011004a0a9c00d8009071200c433082c1037a016c076800f005600341c1802f26223bf425282fd00920b642e6934c809300047e68edd1f8a43d47e54011800200c40158009071200941538059001a0e0c00881e5009a03dc07a80e9097a01240d38dfd0a9a17442ea83d880230004015803100120e24012802f00b2515c0068383054e0b0403080f701ea03a425e81050862014c0088efd27ca16cc153934501d217dc92480d3009d0186004838900b20136232804c80b3002478b8388806300bc015800907120094233865928ae) (q (ReplayFast.packedGroup 5 0x2e5c5ee8c3d1856313c61b8609013a15043588f071789002e001800f000229cc86a8b08800f000c002800f00120e240068001158e0004003851328ae47fc1df8c251c362ee41a080fb01ea04bc18184c70b424edc9a68efd0b9646fca0e802c800f00042b78c890706000432c805d23e610240f580f51fce3fec0858e2a800700040048389000a003c0f48007000628e40378001144e28bc17089ef078628fc1d3853f209a412482286b302c9000e0048389000a01bc00081e9000e003c09b83c30016000c615400b801e00241c4800503d2001c1e180370016010c17580ab230e024c2328398801700040048389015226bc164876f0f2a0f0c0f4800b003e2b5a005c00102361a142c38533000229cc5788ad7160a2b9404e842c800f000400780090712001400580a9001a001c01b89af002601d407a804305d6026c8c382c90ee61c842b580c68027000408d830f28ae3bf41a381ef09ee1a2c34282d11c3e3f147e58fd3006638ca005c6ed017e0152002c001001e00241c4800b002a004c002939f03ae380c0308f94800b00241c4800501ee00540098573050a515200ac0010016001407d82570026005400b80190ae6075c8458e6b210e0cdc00e8beb18c231cc4d783ec8033004c00280f7001200841c44017800a03ec1a4800b077e005a00ac001001e002c00282570026005c07d8009071244cc00a939f03ae00648458e6b210e0cdc013401980120e240058005002e03dc00c4013800a03dc00483890a3a002c910921d098a0014155845b01ee00241c492511ece006a005c001000a03ec07b8257001e00241c4800b0df21bcc2338023004a15cc0eb80130bb6170c2ee85af004e38b47ff83331fe5009622a939f078e020c8e940138002008c00586f3000a03ec07b8257001e15cc0eb8013004a009c015802f1cc60cc472a402f866e0ccc83a402d80022e345d883ed174d00ae72e907f066a41c2013c00118562e845f58c7318324d7402f40258df217542f08025005a0ef400081d70ae600ac9ae8027200a38b419b8ffe805b0de420540258002075c2b98025077a0004015935d043e009a015c001172e2864627803b186d009604d80010746075c00e8b8f26ba0b1c3b7877321361c8401a8025004f00045d08beb18e6017c60c402380120e2400280f700161be437980198b2a00f2009c0090712089c12285c103ce40147728f1d1f4a05748d6400b800a00241c4800b01ee1472005c00b0dee001407b80090712004c0a485cf0032161a009c00100161bdc00282eb0556116c07d80130b0e0f742b2801f069631c2009c00b000a0bac04d800f01f6095c300801305de) (ReplayFast.packedGroup 2 0x4100022b1c0018459000a00241c480070002002c0028009071200348f9801115410036000800b135e2a840148b088017000c0048389000a0aac16b931301aa0b5c232834f2626018c33c840880070014004838900061154003d39f07f603e2001c00d0002001c001800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35042 : (runProg 6 (evenMask 217) (s35042,get4 s35042 0) p35042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R (R Z7671 u24 24) u108 108),(R u1 Z3 1)⟩,⟨Z1307,(R (R Z4823 u60 60) u72 72),Z1307,Z1307⟩,⟨Z2234,Z5639,Z2234,Z2234⟩,⟨Z2946,Z6766,Z2946,Z2946⟩⟩,⟨⟨(R Z165 u12 12),(R (R (R Z4210 u15 15) u79 79) u96 96),(R Z7825 u108 108),(R Z165 u12 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),(R Z5799 u60 60),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3085,Z6953,Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4422,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1762,(R (R Z5301 u15 15) u79 79),Z1762,Z1762⟩,⟨(R Z2652 u60 60),(R Z6172 u74 74),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩,⟨⟨Z1102,(R Z4662 u60 60),Z1102,Z1102⟩,⟨Z1971,(R Z5417 u84 84),Z1971,Z1971⟩,⟨(R Z2808 u39 39),(R Z6488 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3637,Z7543,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R Z7702 u99 99),(R u65 Z28 65)⟩,⟨(R Z1357 u74 74),(R Z4859 u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u45 Z2299 45),(R (R Z5699 u60 60) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R Z6819 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4235 u15 15) u79 79) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1531 93),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R Z5864 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7083 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z905,(R Z4494 u112 112),Z905,Z905⟩,⟨Z1827,(R Z5330 u84 84),Z1827,Z1827⟩,⟨Z2681,Z6244,Z2681,Z2681⟩,⟨Z3395,(R Z7352 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1137,(R Z4695 u112 112),Z1137,Z1137⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5468 u112 112),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2830 103),(R Z6544 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3708,(R Z7572 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4008 u72 72) u96 96),(R Z7735 u99 99),(R u1 Z45 1)⟩,⟨Z1396,(R (R (R Z4895 u60 60) u72 72) u112 112),Z1396,Z1396⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5735 u60 60) u96 96),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3011,(R Z6841 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4266 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5259 u15 15) u79 79) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2551 113),(R Z6001 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R Z7144 u64 64) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z962,(R Z4548 u96 96),Z962,Z962⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5369 u84 84) u96 96),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2754,(R Z6368 u99 99),Z2754,Z2754⟩,⟨Z3503,(R (R Z7503 u24 24) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z1177,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1177,Z1177⟩,⟨Z2068,(R Z5554 u112 112),Z2068,Z2068⟩,⟨Z2870,(R Z6604 u108 108),Z2870,Z2870⟩,⟨Z3762,(R Z7622 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4048 u72 72),(R (R Z7775 u64 64) u99 99),(R u1 Z102 1)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R (R Z5207 u15 15) u79 79) u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2385 45),(R Z5769 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3035,(R (R Z6868 u64 64) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z536 u12 12),(R Z4308 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1723,(R (R Z5278 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z6068 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3260,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z1004,(R Z4602 u112 112),Z1004,Z1004⟩,⟨Z1937,(R Z5389 u84 84),Z1937,Z1937⟩,⟨Z2777,Z6432,Z2777,Z2777⟩,⟨Z3582,(R Z7521 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z1199,(R (R Z4790 u72 72) u84 84),Z1199,Z1199⟩,⟨Z2157,(R (R Z5605 u60 60) u96 96),Z2157,Z2157⟩,⟨Z2886,Z6660,Z2886,Z2886⟩,⟨Z3818,(R (R Z7651 u24 24) u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R Z7679 u24 24),(R u1 Z9 1)⟩,⟨Z1322,(R Z4836 u72 72),Z1322,Z1322⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5645 u112 112),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2965,Z6795,Z2965,Z2965⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4216 u15 15) u79 79),Z7835,(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1490 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z5807 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3093,(R (R Z6975 u24 24) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4443,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),(R (R (R Z5305 u15 15) u79 79) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2660,(R Z6192 u74 74),Z2660,Z2660⟩,⟨Z3327,(R Z7311 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R Z1117 u24 24),Z4670,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2006 103),Z5433,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2815,(R Z6500 u99 99),Z2815,Z2815⟩,⟨Z3644,(R Z7548 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3950,(R Z7712 u108 108),(R u65 Z32 65)⟩,⟨Z1368,(R Z4864 u72 72),Z1368,Z1368⟩,⟨(R u45 Z2305 45),(R Z5711 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2988,(R Z6823 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4240 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1535 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z5942,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),Z7087,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z926,(R Z4516 u96 96),Z926,Z926⟩,⟨Z1831,(R Z5345 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6260 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3417,Z7390,Z3417,Z3417⟩⟩,⟨⟨Z1143,(R Z4704 u112 112),Z1143,Z1143⟩,⟨Z2043,(R Z5494 u112 112),Z2043,Z2043⟩,⟨Z2835,Z6560,Z2835,Z2835⟩,⟨Z3725,Z7578,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u72 72),Z7743,(R u65 Z67 65)⟩,⟨Z1406,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2332 45),(R Z5741 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R (R Z6849 u99 99) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R Z4274 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5264 u15 15) u79 79) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3233 u64 64),(R (R Z7203 u24 24) u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4561,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5375 u84 84),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2762,Z6384,Z2762,Z2762⟩,⟨Z3512,(R Z7507 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z1182,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1182,Z1182⟩,⟨(R u109 Z2115 109),(R Z5579 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2874,Z6620,Z2874,Z2874⟩,⟨Z3767,(R Z7635 u24 24),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4194 u15 15) u79 79),(R Z7789 u99 99),(R u65 Z116 65)⟩,⟨(R u76 Z1455 76),(R (R (R Z5211 u15 15) u79 79) u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5775,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3043,(R Z6877 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z542 76),Z4336,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1736,(R (R (R Z5282 u15 15) u60 60) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6084,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3292,(R (R Z7239 u74 74) u99 99),Z3292,Z3292⟩⟩,⟨⟨(R Z1011 u24 24),Z4608,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1946,(R Z5401 u84 84),Z1946,Z1946⟩,⟨Z2781,(R Z6448 u64 64),Z2781,Z2781⟩,⟨Z3594,(R Z7530 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R Z4795 u72 72) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5611,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2890,Z6676,Z2890,Z2890⟩,⟨Z3823,(R (R Z7657 u24 24) u99 99),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R (R Z7686 u24 24) u64 64),(R u65 Z20 65)⟩,⟨Z1335,(R (R Z4844 u72 72) u112 112),Z1335,Z1335⟩,⟨Z2244,(R Z5656 u96 96),Z2244,Z2244⟩,⟨(R Z2972 u60 60),(R Z6805 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4226 u15 15) u79 79),(R Z7847 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1497 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z5811 u60 60),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3101 u108 108),(R (R Z7008 u64 64) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R (R Z5309 u15 15) u79 79),Z1819,Z1819⟩,⟨Z2668,(R (R Z6208 u74 74) u108 108),Z2668,Z2668⟩,⟨Z3339,Z7315,Z3339,Z3339⟩⟩,⟨⟨Z1122,(R Z4676 u112 112),Z1122,Z1122⟩,⟨(R u103 Z2013 103),(R Z5443 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2819 103),Z6516,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3651,(R Z7556 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3984 u15 15) u72 72) u79 79),(R Z7722 u64 64),(R u1 Z37 1)⟩,⟨Z1378,(R Z4872 u72 72),Z1378,Z1378⟩,⟨(R u109 Z2315 109),(R Z5715 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4246 u15 15) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1555 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z5968,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3183,(R Z7107 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R Z931 u84 84),(R Z4532 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1835,(R Z5353 u84 84),Z1835,Z1835⟩,⟨Z2731,Z6280,Z2731,Z2731⟩,⟨Z3430,(R Z7492 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z1147,(R Z4712 u60 60),Z1147,Z1147⟩,⟨Z2047,(R Z5501 u112 112),Z2047,Z2047⟩,⟨Z2846,(R Z6572 u99 99),Z2846,Z2846⟩,⟨Z3732,(R Z7587 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4032 u72 72) u112 112),(R Z7749 u108 108),Z88⟩,⟨Z1410,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2360 109),(R Z5748 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3026,(R Z6856 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4280 u84 84),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5268 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R Z6028 u64 64),Z2574,Z2574⟩,⟨Z3243,(R Z7207 u74 74),Z3243,Z3243⟩⟩,⟨⟨Z988,(R Z4572 u112 112),Z988,Z988⟩,⟨(R u109 Z1905 109),(R (R Z5379 u60 60) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z6400 u64 64),Z2769,Z2769⟩,⟨Z3534,Z7512,Z3534,Z3534⟩⟩,⟨⟨Z1187,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z5592,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,(R Z6636 u108 108),Z2878,Z2878⟩,⟨Z3793,(R Z7639 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4199 u15 15) u79 79),(R Z7800 u108 108),(R u65 Z128 65)⟩,⟨(R u29 Z1471 29),(R (R Z5216 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2457 u16 16),(R (R Z5780 u60 60) u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3048,(R Z6903 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z558,(R Z4358 u60 60),Z558,Z558⟩,⟨Z1751,(R (R (R Z5293 u15 15) u79 79) u112 112),Z1751,Z1751⟩,⟨(R u113 Z2614 113),(R Z6100 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3312 u96 96),(R Z7249 u74 74),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u29 Z1057 29),Z4618,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1951,(R (R Z5408 u84 84) u112 112),Z1951,Z1951⟩,⟨Z2785,(R Z6456 u24 24),Z2785,Z2785⟩,⟨Z3616,(R Z7534 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z1254,(R Z4809 u72 72),Z1254,Z1254⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3829,(R Z7662 u24 24),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7690 u108 108),(R u65 Z24 65)⟩,⟨Z1348,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1348,Z1348⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5667 u112 112),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2978,(R Z6811 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4231 u15 15) u79 79),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1504 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),Z5848,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3105,(R (R Z7041 u24 24) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z895,Z4466,Z895,Z895⟩,⟨Z1823,(R (R Z5316 u84 84) u96 96),Z1823,Z1823⟩,⟨(R Z2677 u84 84),(R Z6224 u74 74),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3359,(R Z7335 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z1132,Z4690,Z1132,Z1132⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5461 u60 60) u96 96),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u103 Z2823 103),(R Z6532 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3677,(R Z7568 u24 24),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3991 u72 72),(R Z7729 u64 64),(R u1 Z41 1)⟩,⟨Z1388,(R (R Z4884 u72 72) u112 112),Z1388,Z1388⟩,⟨(R u109 Z2320 109),(R (R Z5722 u60 60) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,Z6836,Z2996,Z2996⟩⟩,⟨⟨Z354,(R (R Z4251 u15 15) u79 79),Z354,Z354⟩,⟨(R u29 Z1568 29),(R (R (R Z5255 u15 15) u60 60) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z5988,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3205,(R Z7112 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z936,(R Z4540 u96 96),Z936,Z936⟩,⟨Z1856,(R (R Z5360 u60 60) u84 84),Z1856,Z1856⟩,⟨Z2745,Z6352,Z2745,Z2745⟩,⟨Z3495,Z7496,Z3495,Z3495⟩⟩,⟨⟨(R Z1169 u24 24),Z4730,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2053 u39 39),(R Z5533 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6588 u99 99),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3756,(R Z7605 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4042 u72 72),(R Z7762 u64 64),(R u1 Z92 1)⟩,⟨Z1414,(R (R (R (R Z5203 u15 15) u79 79) u84 84) u112 112),Z1414,Z1414⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5756 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3031,(R Z6863 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z512,(R (R Z4294 u84 84) u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5273 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6052,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3255,(R (R Z7214 u64 64) u74 74),Z3255,Z3255⟩⟩,⟨⟨Z997,Z4595,Z997,Z997⟩,⟨Z1924,(R (R Z5385 u84 84) u112 112),Z1924,Z1924⟩,⟨Z2773,(R Z6416 u99 99),Z2773,Z2773⟩,⟨Z3570,Z7516,Z3570,Z3570⟩⟩,⟨⟨Z1195,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1195,Z1195⟩,⟨Z2150,(R Z5598 u96 96),Z2150,Z2150⟩,⟨Z2882,(R (R Z6649 u64 64) u108 108),Z2882,Z2882⟩,⟨Z3810,(R Z7644 u24 24),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4204 u15 15) u79 79),Z7810,Z153⟩,⟨(R u29 Z1476 29),(R (R Z5220 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5786 u60 60),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3079,Z6948,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z599 76),(R Z4402 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1756,(R (R Z5297 u15 15) u79 79),Z1756,Z1756⟩,⟨Z2647,Z6132,Z2647,Z2647⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7273 u74 74) u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1082 93),Z4652,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,(R (R Z5412 u60 60) u84 84),Z1963,Z1963⟩,⟨Z2792,(R Z6472 u24 24),Z2792,Z2792⟩,⟨Z3620,(R Z7539 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1287 93),(R Z4816 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z5634,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z6708 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3845,(R (R Z7667 u24 24) u108 108),Z3845,Z3845⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3855,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u1 Z4 1)⟩,⟨Z1316,(R Z4824 u72 72),Z1316,Z1316⟩,⟨(R (R Z2236 u99 99) u108 108),Z5641,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z2952,(R Z6770 u99 99),Z2952,Z2952⟩⟩,⟨⟨(R Z166 u12 12),(R (R (R Z4211 u15 15) u79 79) u96 96),(R (R Z7826 u64 64) u108 108),(R Z166 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5225 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),Z5800,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3087,(R Z6971 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4426 u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1763,(R (R Z5302 u15 15) u79 79),Z1763,Z1763⟩,⟨(R Z2653 u60 60),(R Z6180 u74 74),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3323,(R Z7308 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z1105,(R Z4663 u60 60),Z1105,Z1105⟩,⟨Z1972,(R Z5420 u96 96),Z1972,Z1972⟩,⟨(R Z2810 u39 39),(R (R Z6489 u24 24) u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3639,Z7544,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R (R Z7704 u64 64) u99 99),(R u65 Z29 65)⟩,⟨(R Z1358 u74 74),(R Z4861 u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2301 45),(R Z5700 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R (R Z6820 u24 24) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4236 u15 15) u79 79) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5243 u15 15) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2519 113),(R Z5865 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7084,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z906,(R Z4496 u112 112),Z906,Z906⟩,⟨Z1828,(R (R Z5335 u84 84) u112 112),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6248 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3399,(R Z7361 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1138,(R Z4696 u112 112),Z1138,Z1138⟩,⟨Z2030,Z5474,Z2030,Z2030⟩,⟨Z2831,Z6548,Z2831,Z2831⟩,⟨Z3710,(R Z7573 u24 24),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u72 72),(R (R Z7740 u64 64) u99 99),(R u65 Z62 65)⟩,⟨Z1401,(R (R Z4896 u72 72) u112 112),Z1401,Z1401⟩,⟨Z2329,(R Z5736 u96 96),Z2329,Z2329⟩,⟨Z3012,Z6842,Z3012,Z3012⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4267 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5261 u15 15) u79 79) u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2552 113),(R Z6003 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨Z979,(R Z4550 u96 96),Z979,Z979⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R Z5370 u60 60) u84 84) u96 96),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2755,Z6371,Z2755,Z2755⟩,⟨Z3505,(R Z7504 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z1179,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1179,Z1179⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5567 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2871,Z6608,Z2871,Z2871⟩,⟨Z3763,Z7625,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4190 u15 15) u79 79) u84 84),(R (R Z7776 u99 99) u108 108),(R u1 Z103 1)⟩,⟨(R u76 Z1442 76),(R (R Z5208 u15 15) u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2394 45),Z5770,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3037,Z6871,Z3037,Z3037⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4312 u84 84),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1733,(R (R Z5279 u15 15) u79 79),Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z6072,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3261,(R (R Z7232 u24 24) u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1005,(R Z4603 u112 112),Z1005,Z1005⟩,⟨Z1940,(R Z5397 u84 84),Z1940,Z1940⟩,⟨Z2778,Z6436,Z2778,Z2778⟩,⟨Z3585,(R Z7522 u99 99),Z3585,Z3585⟩⟩,⟨⟨Z1200,(R (R Z4792 u72 72) u84 84),Z1200,Z1200⟩,⟨Z2170,(R Z5606 u96 96),Z2170,Z2170⟩,⟨Z2887,Z6664,Z2887,Z2887⟩,⟨Z3820,(R (R Z7652 u24 24) u99 99),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R Z7680 u24 24),(R u1 Z11 1)⟩,⟨Z1323,(R (R Z4838 u72 72) u96 96),Z1323,Z1323⟩,⟨(R (R Z2240 u99 99) u108 108),Z5648,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z2967 u60 60),Z6798,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z194,(R (R Z4218 u15 15) u79 79),(R Z7841 u64 64),Z194⟩,⟨(R u93 Z1492 93),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R (R Z5808 u60 60) u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3096,(R (R Z6981 u24 24) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4448,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1789,Z1789⟩,⟨Z2662,(R Z6196 u74 74),Z2662,Z2662⟩,⟨Z3328,Z7312,Z3328,Z3328⟩⟩,⟨⟨(R Z1118 u24 24),Z4671,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2007 103),Z5434,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2816 103),Z6504,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3645,(R Z7549 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3959,(R Z7715 u108 108),(R u65 Z34 65)⟩,⟨Z1369,(R (R Z4865 u60 60) u72 72),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R (R Z5712 u96 96) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R Z6824 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4242 u15 15) u60 60) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2524 49),Z5956,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),(R Z7088 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z927,(R Z4518 u96 96),Z927,Z927⟩,⟨Z1832,(R Z5346 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R Z6268 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3422,(R Z7489 u24 24),Z3422,Z3422⟩⟩,⟨⟨Z1144,(R Z4706 u112 112),Z1144,Z1144⟩,⟨Z2044,Z5498,Z2044,Z2044⟩,⟨Z2840,Z6564,Z2840,Z2840⟩,⟨Z3726,(R Z7581 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4026 u72 72),Z7745,(R u65 Z68 65)⟩,⟨Z1407,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1407,Z1407⟩,⟨(R u45 Z2334 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3022 u60 60),(R Z6850 u99 99),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4275 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R (R Z5265 u15 15) u60 60) u79 79) u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6016,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3234 u64 64),(R Z7204 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4564,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1870 u108 108),(R Z5376 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2763,Z6388,Z2763,Z2763⟩,⟨Z3528,(R Z7509 u24 24),Z3528,Z3528⟩⟩,⟨⟨Z1183,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1183,Z1183⟩,⟨(R u109 Z2116 109),(R Z5580 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2875,Z6624,Z2875,Z2875⟩,⟨Z3769,(R (R Z7636 u24 24) u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4195 u15 15) u79 79),(R (R Z7790 u64 64) u99 99),(R u65 Z117 65)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5212 u15 15) u79 79),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨Z2440,(R Z5776 u60 60),Z2440,Z2440⟩,⟨Z3044,(R Z6882 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z546 76),Z4344,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1737,(R (R Z5283 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z6088,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3295,(R (R Z7241 u74 74) u108 108),Z3295,Z3295⟩⟩,⟨⟨Z1042,(R Z4610 u60 60),Z1042,Z1042⟩,⟨Z1947,(R Z5402 u84 84),Z1947,Z1947⟩,⟨Z2782,(R Z6449 u24 24),Z2782,Z2782⟩,⟨Z3613,(R Z7531 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R (R Z4796 u60 60) u72 72) u84 84),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5612 u112 112),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2891,Z6680,Z2891,Z2891⟩,⟨Z3824,(R (R (R Z7659 u24 24) u64 64) u99 99),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R (R Z7687 u24 24) u64 64),(R u65 Z21 65)⟩,⟨Z1337,(R (R Z4849 u72 72) u96 96),Z1337,Z1337⟩,⟨Z2247,(R (R Z5658 u96 96) u112 112),Z2247,Z2247⟩,⟨Z2973,(R Z6806 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4227 u15 15) u79 79),(R Z7848 u64 64),(R u65 Z227 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5234 u15 15) u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2511 113),(R Z5840 u60 60),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3102 u108 108),Z7028,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R (R (R Z5310 u15 15) u60 60) u79 79),Z1820,Z1820⟩,⟨Z2671,(R Z6212 u74 74),Z2671,Z2671⟩,⟨Z3351,Z7317,Z3351,Z3351⟩⟩,⟨⟨Z1124,Z4680,Z1124,Z1124⟩,⟨(R u103 Z2019 103),(R Z5449 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,Z6520,Z2820,Z2820⟩,⟨Z3668,Z7559,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u72 72) u84 84),Z7725,(R u1 Z38 1)⟩,⟨Z1380,(R (R Z4873 u60 60) u72 72),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z5716 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R Z6830 u99 99),Z2993,Z2993⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4247 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1557 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z5976,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3195,(R Z7108 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4534 u96 96) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1836,(R Z5357 u84 84),Z1836,Z1836⟩,⟨Z2734,Z6284,Z2734,Z2734⟩,⟨Z3488,Z7493,Z3488,Z3488⟩⟩,⟨⟨Z1148,Z4719,Z1148,Z1148⟩,⟨Z2048,(R Z5502 u112 112),Z2048,Z2048⟩,⟨Z2852,(R (R Z6576 u99 99) u108 108),Z2852,Z2852⟩,⟨Z3733,(R Z7596 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4038 u60 60) u72 72),(R (R Z7753 u64 64) u108 108),(R u1 Z89 1)⟩,⟨Z1411,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2361 109),(R (R Z5750 u60 60) u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3028,Z6857,Z3028,Z3028⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4288 u84 84),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5270 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6032,Z2575,Z2575⟩,⟨Z3244,(R (R Z7208 u74 74) u108 108),Z3244,Z3244⟩⟩,⟨⟨Z991,Z4584,Z991,Z991⟩,⟨(R u109 Z1906 109),(R Z5380 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6404 u24 24),Z2770,Z2770⟩,⟨Z3536,(R Z7513 u99 99),Z3536,Z3536⟩⟩,⟨⟨Z1190,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1190,Z1190⟩,⟨Z2133,(R Z5593 u112 112),Z2133,Z2133⟩,⟨Z2879,(R Z6640 u108 108),Z2879,Z2879⟩,⟨Z3794,(R Z7640 u24 24),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4200 u15 15) u79 79),(R (R Z7802 u64 64) u108 108),(R Z139 u99 99)⟩,⟨(R u29 Z1472 29),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5781 u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,Z6918,Z3049,Z3049⟩⟩,⟨⟨(R Z564 u79 79),(R Z4359 u60 60),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1752,(R (R Z5294 u15 15) u79 79),Z1752,Z1752⟩,⟨(R u113 Z2616 113),Z6108,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R (R Z7264 u64 64) u74 74) u99 99),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1070 93),Z4619,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,(R (R (R Z5409 u60 60) u84 84) u112 112),Z1954,Z1954⟩,⟨Z2786,(R (R Z6460 u24 24) u99 99),Z2786,Z2786⟩,⟨Z3617,(R Z7536 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4811 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z5616,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3830,(R Z7664 u24 24),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7691,(R u65 Z25 65)⟩,⟨(R Z1354 u74 74),(R (R Z4855 u72 72) u96 96),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5675 u112 112),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2979,Z6812,Z2979,Z2979⟩⟩,⟨⟨Z247,(R (R Z4232 u15 15) u79 79),Z247,Z247⟩,⟨(R u29 Z1505 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z5851 u60 60),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7054,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z896,(R Z4470 u96 96),Z896,Z896⟩,⟨Z1824,(R Z5317 u84 84),Z1824,Z1824⟩,⟨(R Z2678 u84 84),(R Z6228 u74 74),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3380,(R (R Z7336 u24 24) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z1133,Z4691,Z1133,Z1133⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5462 u96 96),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u103 Z2827 103),(R Z6533 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3679,(R (R Z7569 u24 24) u99 99),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3994 u72 72),(R Z7731 u64 64),(R u1 Z42 1)⟩,⟨Z1391,(R (R Z4886 u60 60) u72 72),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z5723 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,(R Z6838 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z357,(R (R Z4252 u15 15) u79 79),Z357,Z357⟩,⟨(R u93 Z1590 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z5992,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3206,(R (R Z7117 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z941,(R (R Z4542 u60 60) u96 96),Z941,Z941⟩,⟨Z1857,(R (R Z5363 u84 84) u96 96),Z1857,Z1857⟩,⟨Z2748,(R Z6356 u24 24),Z2748,Z2748⟩,⟨Z3496,(R Z7500 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1170 u24 24),Z4732,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2057 103),(R (R Z5539 u60 60) u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6592 u99 99),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3758,(R Z7611 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4044 u72 72),(R Z7765 u64 64),(R u1 Z99 1)⟩,⟨Z1415,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1415,Z1415⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5757,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3032,(R Z6864 u108 108),Z3032,Z3032⟩⟩,⟨⟨Z532,(R (R Z4296 u84 84) u112 112),Z532,Z532⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5274 u15 15) u60 60) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6056 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3257,(R (R Z7215 u24 24) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z998,Z4596,Z998,Z998⟩,⟨Z1930,(R Z5386 u84 84),Z1930,Z1930⟩,⟨Z2774,Z6420,Z2774,Z2774⟩,⟨Z3572,Z7517,Z3572,Z3572⟩⟩,⟨⟨Z1196,(R (R Z4787 u72 72) u84 84),Z1196,Z1196⟩,⟨Z2151,(R Z5601 u96 96),Z2151,Z2151⟩,⟨Z2883,(R (R Z6651 u64 64) u108 108),Z2883,Z2883⟩,⟨Z3811,(R (R Z7645 u24 24) u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4206 u15 15) u79 79),(R Z7816 u64 64),Z160⟩,⟨(R u29 Z1477 29),(R (R Z5221 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R Z5787 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3080,(R Z6950 u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4404 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1759,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1759,Z1759⟩,⟨(R Z2649 u60 60),(R Z6136 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3317,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4655 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,(R Z5413 u84 84),Z1966,Z1966⟩,⟨Z2796,(R Z6476 u24 24),Z2796,Z2796⟩,⟨Z3632,Z7540,Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1292 93),(R Z4819 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,(R Z5635 u60 60),Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z6712 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3847,(R (R Z7668 u24 24) u108 108),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3856,(R Z7675 u24 24),(R u1 Z5 1)⟩,⟨Z1317,(R (R Z4833 u72 72) u112 112),Z1317,Z1317⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5643 u112 112),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z2953,Z6793,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z4212 u15 15) u79 79) u96 96),(R (R Z7829 u64 64) u108 108),(R u76 Z176 76)⟩,⟨(R u93 Z1488 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2499 49),Z5801,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3089,(R Z6972 u24 24),Z3089,Z3089⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4428 u96 96),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨(R Z1786 u39 39),(R (R (R Z5303 u15 15) u79 79) u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2654 u60 60),(R Z6184 u74 74),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3324,Z7309,Z3324,Z3324⟩⟩,⟨⟨Z1114,(R Z4664 u60 60),Z1114,Z1114⟩,⟨Z1974,Z5421,Z1974,Z1974⟩,⟨(R Z2811 u39 39),(R (R Z6492 u24 24) u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3641,(R Z7545 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,Z7706,(R u65 Z30 65)⟩,⟨(R Z1359 u74 74),(R Z4862 u72 72),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u45 Z2303 45),(R Z5701 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2986,(R Z6821 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4238 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1533 93),(R (R (R Z5244 u15 15) u60 60) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R (R Z5866 u60 60) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7085,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z907,(R Z4502 u60 60),Z907,Z907⟩,⟨Z1829,(R Z5340 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2687 49),Z6252,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3412,(R (R Z7369 u64 64) u99 99),Z3412,Z3412⟩⟩,⟨⟨Z1140,(R (R Z4698 u60 60) u112 112),Z1140,Z1140⟩,⟨Z2041,(R Z5476 u112 112),Z2041,Z2041⟩,⟨(R u103 Z2832 103),Z6552,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3712,(R Z7575 u24 24),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u72 72),(R Z7741 u108 108),(R u65 Z64 65)⟩,⟨Z1403,(R (R Z4898 u60 60) u72 72),Z1403,Z1403⟩,⟨(R u45 Z2330 45),(R Z5739 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3015,(R Z6847 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4270 u84 84) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5262 u15 15) u79 79) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6004 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3228,(R Z7174 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z980,(R Z4552 u96 96),Z980,Z980⟩,⟨(R Z1867 u99 99),(R (R Z5371 u84 84) u96 96),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2757,(R Z6376 u108 108),Z2757,Z2757⟩,⟨Z3506,(R (R Z7505 u24 24) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z1180,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1180,Z1180⟩,⟨(R u45 Z2084 45),(R Z5577 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z6612,Z2872,Z2872⟩,⟨Z3764,(R Z7633 u24 24),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4192 u15 15) u79 79) u84 84),(R (R (R Z7781 u64 64) u99 99) u108 108),(R u1 Z104 1)⟩,⟨Z1443,(R (R Z5209 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5771 u60 60),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3038,(R Z6873 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z538 u15 15),(R Z4326 u96 96),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1734,(R (R (R Z5280 u15 15) u79 79) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z6076 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3263,(R (R Z7235 u24 24) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z1009,(R Z4604 u112 112),Z1009,Z1009⟩,⟨Z1943,(R (R Z5398 u84 84) u112 112),Z1943,Z1943⟩,⟨Z2779,Z6440,Z2779,Z2779⟩,⟨Z3589,Z7523,Z3589,Z3589⟩⟩,⟨⟨Z1231,(R (R Z4793 u72 72) u84 84),Z1231,Z1231⟩,⟨Z2179,Z5608,Z2179,Z2179⟩,⟨Z2888,Z6668,Z2888,Z2888⟩,⟨Z3821,(R (R (R Z7653 u24 24) u99 99) u108 108),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R (R Z7681 u24 24) u64 64),(R u1 Z18 1)⟩,⟨Z1327,(R Z4840 u72 72),Z1327,Z1327⟩,⟨(R Z2241 u99 99),(R Z5653 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2969 u60 60),(R Z6799 u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4219 u15 15) u79 79),Z7844,(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z5809 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3099 u108 108),(R Z6991 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4449 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),(R (R (R Z5307 u15 15) u60 60) u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2665,(R (R Z6200 u74 74) u99 99),Z2665,Z2665⟩,⟨Z3331,(R Z7313 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z1119 u24 24),Z4672,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2011 103),(R Z5438 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2817,(R Z6508 u108 108),Z2817,Z2817⟩,⟨Z3647,(R Z7550 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R Z7717 u64 64) u108 108),Z35⟩,⟨Z1370,(R Z4869 u72 72),Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z5713 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R Z6826 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z300,(R (R (R Z4243 u15 15) u60 60) u79 79),Z300,Z300⟩,⟨Z1553,(R (R Z5248 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),Z7089,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z928,(R Z4520 u96 96),Z928,Z928⟩,⟨Z1833,(R (R Z5347 u84 84) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6272,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩,⟨⟨Z1145,(R Z4707 u112 112),Z1145,Z1145⟩,⟨Z2045,(R Z5499 u112 112),Z2045,Z2045⟩,⟨Z2841,(R Z6568 u64 64),Z2841,Z2841⟩,⟨Z3729,Z7582,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u72 72),(R Z7747 u64 64),(R u65 Z71 65)⟩,⟨Z1408,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2335 45),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3023 u60 60),(R Z6851 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4276 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5266 u15 15) u79 79) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z6020,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3235 u64 64),(R Z7205 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4566,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1894 u39 39),(R (R Z5377 u84 84) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,Z6392,Z2764,Z2764⟩,⟨Z3531,(R Z7510 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z1184,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1184,Z1184⟩,⟨(R u109 Z2121 109),Z5588,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2876,(R Z6628 u64 64),Z2876,Z2876⟩,⟨Z3773,(R Z7637 u24 24),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4196 u15 15) u79 79),(R (R Z7795 u64 64) u99 99),(R u65 Z125 65)⟩,⟨(R u29 Z1468 29),(R (R Z5213 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2446,Z5777,Z2446,Z2446⟩,⟨Z3046,Z6887,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z547 76),(R Z4350 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1749,(R (R Z5284 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6092,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3301,(R Z7245 u74 74),Z3301,Z3301⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4612 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,(R Z5404 u84 84),Z1948,Z1948⟩,⟨Z2783,(R Z6451 u24 24),Z2783,Z2783⟩,⟨Z3614,(R (R Z7532 u99 99) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z4804 u72 72),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R Z2187 u74 74),Z5613,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2892,Z6684,Z2892,Z2892⟩,⟨Z3826,(R (R Z7660 u24 24) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R Z7688 u99 99),(R u65 Z22 65)⟩,⟨Z1342,(R (R Z4852 u72 72) u96 96),Z1342,Z1342⟩,⟨Z2253,(R Z5659 u96 96),Z2253,Z2253⟩,⟨Z2975,Z6807,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4228 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1501 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z5843 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3103 u108 108),Z7029,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z883,Z4454,Z883,Z883⟩,⟨Z1821,(R (R (R Z5311 u15 15) u60 60) u79 79),Z1821,Z1821⟩,⟨Z2675,(R Z6216 u74 74),Z2675,Z2675⟩,⟨Z3352,(R Z7319 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1127,(R Z4682 u60 60),Z1127,Z1127⟩,⟨(R u103 Z2023 103),(R Z5451 u60 60),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2821 103),Z6524,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3672,(R Z7565 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3988 u72 72) u84 84),(R Z7726 u64 64),(R u1 Z39 1)⟩,⟨Z1382,(R Z4874 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z5718 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,(R Z6832 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4248 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1564 29),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z5980,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3196,(R Z7110 u24 24),Z3196,Z3196⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4536 u96 96) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1837,(R (R Z5358 u84 84) u112 112),Z1837,Z1837⟩,⟨Z2736,Z6288,Z2736,Z2736⟩,⟨Z3489,(R Z7494 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z1161,(R Z4722 u60 60),Z1161,Z1161⟩,⟨Z2049,(R Z5521 u96 96),Z2049,Z2049⟩,⟨(R Z2861 u64 64),(R Z6580 u99 99),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3735,(R Z7597 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4039 u60 60) u72 72),(R Z7758 u64 64),(R u1 Z90 1)⟩,⟨Z1412,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1412,Z1412⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5754,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3029,Z6860,Z3029,Z3029⟩⟩,⟨⟨(R Z483 u12 12),(R Z4289 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5271 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6036 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3246,(R Z7209 u74 74),Z3246,Z3246⟩⟩,⟨⟨Z992,Z4587,Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5381 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,Z6408,Z2771,Z2771⟩,⟨Z3540,Z7514,Z3540,Z3540⟩⟩,⟨⟨Z1191,(R (R (R (R Z4781 u15 15) u60 60) u72 72) u79 79),Z1191,Z1191⟩,⟨Z2136,Z5594,Z2136,Z2136⟩,⟨Z2880,(R Z6644 u108 108),Z2880,Z2880⟩,⟨Z3799,(R Z7641 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4202 u15 15) u79 79),Z7805,Z141⟩,⟨(R u29 Z1474 29),(R (R Z5218 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5782 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3050,Z6946,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4380 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1754,(R (R (R Z5295 u15 15) u60 60) u79 79),Z1754,Z1754⟩,⟨(R Z2626 u99 99),Z6120,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7269 u74 74),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1076 93),Z4620,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R (R Z5410 u84 84) u112 112),Z1957,Z1957⟩,⟨Z2787,(R Z6464 u24 24),Z2787,Z2787⟩,⟨Z3618,(R Z7537 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4814 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z5620 u112 112),Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R Z6700 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3842,(R Z7665 u24 24),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7696 u64 64),(R u65 Z26 65)⟩,⟨Z1355,(R (R (R Z4856 u60 60) u72 72) u96 96),Z1355,Z1355⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5688 u112 112),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2982,(R Z6817 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z263,(R (R (R Z4233 u15 15) u79 79) u112 112),Z263,Z263⟩,⟨(R u29 Z1507 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R Z5861 u60 60),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7056 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z897,(R Z4472 u96 96),Z897,Z897⟩,⟨Z1825,(R (R Z5322 u84 84) u112 112),Z1825,Z1825⟩,⟨(R Z2679 u84 84),(R (R Z6232 u64 64) u74 74),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3382,(R Z7340 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z1134,Z4692,Z1134,Z1134⟩,⟨(R u103 Z2027 103),Z5464,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2828,(R Z6536 u99 99),Z2828,Z2828⟩,⟨Z3689,(R Z7570 u24 24),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u72 72),(R Z7733 u99 99),(R u1 Z43 1)⟩,⟨Z1394,(R (R Z4891 u60 60) u72 72),Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R (R Z5733 u96 96) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R Z6839 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z360,(R Z4262 u84 84),Z360,Z360⟩,⟨(R u93 Z1592 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z5996 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3207,(R Z7127 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z959,(R (R Z4544 u60 60) u96 96),Z959,Z959⟩,⟨Z1860,(R (R Z5366 u84 84) u96 96),Z1860,Z1860⟩,⟨Z2749,Z6360,Z2749,Z2749⟩,⟨Z3498,(R Z7501 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R Z1172 u24 24),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2059 103),Z5542,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2867,(R Z6596 u99 99),Z2867,Z2867⟩,⟨Z3759,(R Z7612 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4046 u72 72),(R Z7767 u64 64),(R u1 Z100 1)⟩,⟨Z1418,(R (R (R (R Z5205 u15 15) u60 60) u79 79) u84 84),Z1418,Z1418⟩,⟨Z2382,(R Z5758 u60 60),Z2382,Z2382⟩,⟨Z3033,(R Z6866 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4300 u84 84),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5275 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6060,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3258,(R (R Z7227 u24 24) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z999,Z4597,Z999,Z999⟩,⟨Z1931,(R (R Z5387 u60 60) u84 84),Z1931,Z1931⟩,⟨Z2775,(R Z6424 u108 108),Z2775,Z2775⟩,⟨Z3575,Z7519,Z3575,Z3575⟩⟩,⟨⟨Z1197,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1197,Z1197⟩,⟨Z2152,(R (R Z5603 u96 96) u112 112),Z2152,Z2152⟩,⟨Z2884,(R (R Z6652 u64 64) u108 108),Z2884,Z2884⟩,⟨Z3813,(R Z7646 u24 24),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4207 u15 15) u79 79),(R Z7817 u64 64),(R Z163 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),Z5788,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3082,Z6951,Z3082,Z3082⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4418,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1760,(R (R Z5299 u15 15) u79 79),Z1760,Z1760⟩,⟨(R Z2650 u60 60),Z6152,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3318,(R Z7285 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z1091,(R Z4656 u112 112),Z1091,Z1091⟩,⟨Z1968,(R (R Z5415 u60 60) u84 84),Z1968,Z1968⟩,⟨Z2802,(R Z6480 u24 24),Z2802,Z2802⟩,⟨Z3633,Z7541,Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1293 93),(R Z4820 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,Z5636,Z2211,Z2211⟩,⟨(R u113 Z2939 113),(R Z6719 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3848,(R (R Z7669 u24 24) u108 108),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R (R Z7677 u24 24) u64 64),(R u1 Z8 1)⟩,⟨Z1321,(R (R Z4835 u60 60) u72 72),Z1321,Z1321⟩,⟨(R Z2238 u108 108),(R (R Z5644 u60 60) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2964,(R Z6794 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4215 u15 15) u79 79),(R (R Z7831 u64 64) u108 108),(R u76 Z182 76)⟩,⟨(R u93 Z1489 93),(R (R Z5228 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z5806,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3091,(R Z6974 u24 24),Z3091,Z3091⟩⟩,⟨⟨Z830,Z4430,Z830,Z830⟩,⟨(R Z1787 u39 39),(R (R (R (R Z5304 u15 15) u60 60) u79 79) u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,(R (R Z6188 u24 24) u74 74),Z2659,Z2659⟩,⟨Z3326,Z7310,Z3326,Z3326⟩⟩,⟨⟨(R Z1116 u24 24),Z4668,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,(R Z5426 u112 112),Z1975,Z1975⟩,⟨(R Z2812 u39 39),Z6496,(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3642,(R Z7546 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3895 u72 72),(R Z7711 u64 64),(R u65 Z31 65)⟩,⟨Z1360,(R (R Z4863 u72 72) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2304 45),(R Z5710 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R (R Z6822 u24 24) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4239 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5245 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2522,Z5938,Z2522,Z2522⟩,⟨Z3158,(R Z7086 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4512,Z908,Z908⟩,⟨Z1830,(R Z5342 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2693 49),Z6256,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3413,(R Z7376 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z1142,(R (R Z4700 u60 60) u112 112),Z1142,Z1142⟩,⟨Z2042,(R Z5489 u112 112),Z2042,Z2042⟩,⟨(R u103 Z2833 103),Z6556,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3716,(R (R Z7577 u24 24) u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u72 72),Z7742,(R u65 Z65 65)⟩,⟨Z1404,(R Z4899 u72 72),Z1404,Z1404⟩,⟨(R u45 Z2331 45),(R (R Z5740 u60 60) u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3017,(R Z6848 u99 99),Z3017,Z3017⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4272 u84 84) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3229,(R Z7202 u74 74),Z3229,Z3229⟩⟩,⟨⟨Z981,Z4556,Z981,Z981⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5373 u84 84),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2759,Z6380,Z2759,Z2759⟩,⟨Z3510,(R Z7506 u24 24),Z3510,Z3510⟩⟩,⟨⟨Z1181,(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),Z1181,Z1181⟩,⟨(R u109 Z2110 109),(R (R Z5578 u60 60) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2873,Z6616,Z2873,Z2873⟩,⟨Z3765,(R (R Z7634 u24 24) u99 99),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4193 u15 15) u79 79),(R (R Z7786 u64 64) u99 99),(R u65 Z115 65)⟩,⟨(R u76 Z1449 76),(R (R Z5210 u15 15) u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2420 109),Z5772,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,Z6876,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z541 76),(R Z4328 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1735,(R (R Z5281 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6080,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3291,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3291,Z3291⟩⟩,⟨⟨(R Z1010 u24 24),Z4606,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1945,(R Z5399 u84 84),Z1945,Z1945⟩,⟨Z2780,Z6444,Z2780,Z2780⟩,⟨Z3591,(R Z7524 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2183 u108 108),Z5610,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2889,(R Z6672 u64 64),Z2889,Z2889⟩,⟨Z3822,(R (R Z7655 u24 24) u99 99),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R (R Z7684 u24 24) u64 64),(R u65 Z19 65)⟩,⟨Z1329,(R Z4843 u72 72),Z1329,Z1329⟩,⟨Z2243,(R Z5654 u96 96),Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z6800,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4220 u15 15) u79 79),Z7846,(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),(R (R (R Z5232 u15 15) u60 60) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z5810 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3100,(R Z7000 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4450 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z5308 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2666,(R Z6204 u74 74),Z2666,Z2666⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4675 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2012 103),Z5441,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2818,Z6512,Z2818,Z2818⟩,⟨Z3649,(R (R Z7551 u64 64) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3983 u15 15) u72 72) u79 79),Z7720,(R u1 Z36 1)⟩,⟨Z1375,(R (R Z4871 u72 72) u112 112),Z1375,Z1375⟩,⟨(R u109 Z2314 109),(R (R Z5714 u60 60) u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R (R Z6828 u24 24) u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R (R Z4244 u15 15) u60 60) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u29 Z1554 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z5964 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),(R Z7095 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4528 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1834,(R Z5348 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6276,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3427,Z7491,Z3427,Z3427⟩⟩,⟨⟨Z1146,(R Z4708 u112 112),Z1146,Z1146⟩,⟨Z2046,(R (R Z5500 u60 60) u112 112),Z2046,Z2046⟩,⟨Z2843,(R Z6569 u99 99),Z2843,Z2843⟩,⟨Z3730,Z7585,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4030 u72 72) u112 112),(R Z7748 u108 108),(R Z87 u74 74)⟩,⟨Z1409,(R (R (R (R Z5197 u15 15) u79 79) u84 84) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3024 u60 60),(R (R Z6855 u64 64) u99 99),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4277 u84 84),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1659,(R (R (R Z5267 u15 15) u79 79) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2558 113),Z6024,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3242,(R (R Z7206 u74 74) u99 99),Z3242,Z3242⟩⟩,⟨⟨(R Z986 u84 84),Z4568,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5378 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,Z6396,Z2768,Z2768⟩,⟨Z3533,(R (R Z7511 u24 24) u64 64),Z3533,Z3533⟩⟩,⟨⟨Z1186,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z5591,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z6632 u108 108),Z2877,Z2877⟩,⟨Z3774,(R Z7638 u24 24),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4198 u15 15) u79 79),(R Z7797 u108 108),(R u65 Z126 65)⟩,⟨(R u29 Z1470 29),(R (R Z5215 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2456 u64 64),(R Z5779 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3047,(R Z6889 u24 24),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z548 76),Z4356,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1750,(R (R Z5292 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u113 Z2612 113),Z6096,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3311 u112 112),(R (R Z7247 u64 64) u74 74),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u29 Z1051 29),Z4616,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1950,(R (R Z5405 u60 60) u84 84),Z1950,Z1950⟩,⟨Z2784,(R Z6452 u24 24),Z2784,Z2784⟩,⟨Z3615,(R Z7533 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4808 u72 72) u112 112),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5614 u60 60),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩,⟨Z3827,(R Z7661 u24 24),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7689,(R u65 Z23 65)⟩,⟨Z1344,(R (R Z4853 u72 72) u96 96),Z1344,Z1344⟩,⟨(R Z2264 u12 12),(R Z5661 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2976,(R Z6809 u99 99),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4230 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1502 29),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R (R Z5844 u60 60) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3104 u108 108),(R Z7039 u74 74),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z894,(R Z4458 u60 60),Z894,Z894⟩,⟨Z1822,(R (R Z5312 u15 15) u79 79),Z1822,Z1822⟩,⟨(R Z2676 u84 84),(R Z6220 u74 74),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3357,(R Z7323 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z1131,Z4688,Z1131,Z1131⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5459 u96 96) u112 112),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2822,Z6528,Z2822,Z2822⟩,⟨Z3675,(R Z7567 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3990 u72 72),Z7727,(R u1 Z40 1)⟩,⟨Z1383,(R Z4883 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z6833,Z2995,Z2995⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4250 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1566 29),(R (R Z5254 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R Z5984 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3198,(R (R Z7111 u24 24) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z934,(R Z4538 u96 96),Z934,Z934⟩,⟨Z1838,(R Z5359 u84 84),Z1838,Z1838⟩,⟨Z2742,(R Z6292 u64 64),Z2742,Z2742⟩,⟨Z3493,Z7495,Z3493,Z3493⟩⟩,⟨⟨Z1167,(R Z4724 u60 60),Z1167,Z1167⟩,⟨Z2050,(R Z5527 u112 112),Z2050,Z2050⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6584 u99 99),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3741,(R (R Z7604 u64 64) u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4040 u60 60) u72 72),Z7761,(R u1 Z91 1)⟩,⟨Z1413,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1413,Z1413⟩,⟨(R u109 Z2363 109),Z5755,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3030,(R Z6862 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4292 u84 84),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5272 u15 15) u79 79) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6048,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3254,(R Z7212 u74 74),Z3254,Z3254⟩⟩,⟨⟨Z993,Z4588,Z993,Z993⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5383 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,Z6412,Z2772,Z2772⟩,⟨Z3564,(R Z7515 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1193,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1193,Z1193⟩,⟨Z2144,Z5596,Z2144,Z2144⟩,⟨Z2881,(R Z6648 u108 108),Z2881,Z2881⟩,⟨Z3800,(R (R Z7642 u24 24) u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4203 u15 15) u79 79),(R Z7807 u64 64),Z147⟩,⟨(R u29 Z1475 29),(R (R (R Z5219 u15 15) u60 60) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5784,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3051,(R Z6947 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4381,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1755,(R (R Z5296 u15 15) u79 79),Z1755,Z1755⟩,⟨Z2628,Z6128,Z2628,Z2628⟩,⟨(R (R Z3315 u96 96) u112 112),(R (R Z7271 u64 64) u74 74),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1077 93),Z4651,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,(R (R Z5411 u84 84) u112 112),Z1962,Z1962⟩,⟨Z2789,(R (R Z6468 u24 24) u108 108),Z2789,Z2789⟩,⟨Z3619,(R (R Z7538 u64 64) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1286 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z5632,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6704,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3843,(R (R Z7666 u24 24) u64 64),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R Z7699 u99 99),(R u65 Z27 65)⟩,⟨(R Z1356 u74 74),(R (R Z4857 u72 72) u96 96),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u45 Z2297 45),(R Z5698 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2983,(R Z6818 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z270,(R (R (R Z4234 u15 15) u79 79) u112 112),Z270,Z270⟩,⟨(R u29 Z1509 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R (R Z5863 u60 60) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7082,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z900,Z4487,Z900,Z900⟩,⟨Z1826,(R (R Z5324 u60 60) u84 84),Z1826,Z1826⟩,⟨(R Z2680 u84 84),Z6240,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3385,(R (R Z7342 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1135,(R Z4694 u112 112),Z1135,Z1135⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5466,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u103 Z2829 103),Z6540,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3690,(R (R Z7571 u24 24) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4006 u72 72) u96 96),(R (R Z7734 u99 99) u108 108),(R u1 Z44 1)⟩,⟨Z1395,(R (R Z4894 u72 72) u112 112),Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R Z5734 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,Z6840,Z2999,Z2999⟩⟩,⟨⟨Z366,(R Z4264 u84 84),Z366,Z366⟩,⟨(R u93 Z1594 93),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z6000,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3208,(R Z7136 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z960,(R Z4546 u96 96),Z960,Z960⟩,⟨Z1863,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1863,Z1863⟩,⟨Z2750,Z6364,Z2750,Z2750⟩,⟨Z3500,(R Z7502 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z1175,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1175,Z1175⟩,⟨(R u103 Z2062 103),Z5553,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,(R (R Z6600 u64 64) u99 99),Z2868,Z2868⟩,⟨Z3761,(R (R Z7617 u64 64) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u72 72),(R (R Z7769 u99 99) u108 108),(R u1 Z101 1)⟩,⟨Z1424,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1424,Z1424⟩,⟨(R u45 Z2383 45),Z5768,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3034,(R Z6867 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4304 u60 60) u84 84),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1712,(R (R Z5276 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6064,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3259,(R (R Z7230 u24 24) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1003,Z4600,Z1003,Z1003⟩,⟨Z1936,(R Z5388 u84 84),Z1936,Z1936⟩,⟨Z2776,Z6428,Z2776,Z2776⟩,⟨Z3581,Z7520,Z3581,Z3581⟩⟩,⟨⟨Z1198,(R (R Z4789 u72 72) u84 84),Z1198,Z1198⟩,⟨Z2156,(R Z5604 u96 96),Z2156,Z2156⟩,⟨Z2885,Z6656,Z2885,Z2885⟩,⟨Z3816,(R Z7647 u24 24),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4208 u15 15) u79 79),(R Z7820 u108 108),Z164⟩,⟨(R u93 Z1484 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),(R Z5797 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3083,(R Z6952 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4420,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1761,(R (R (R Z5300 u15 15) u60 60) u79 79),Z1761,Z1761⟩,⟨Z2651,(R Z6168 u64 64),Z2651,Z2651⟩,⟨Z3319,(R (R Z7286 u64 64) u74 74),Z3319,Z3319⟩⟩,⟨⟨Z1095,Z4660,Z1095,Z1095⟩,⟨Z1969,(R (R Z5416 u60 60) u84 84),Z1969,Z1969⟩,⟨Z2805,(R Z6484 u24 24),Z2805,Z2805⟩,⟨Z3635,Z7542,Z3635,Z3635⟩⟩,⟨⟨Z1304,(R (R Z4821 u72 72) u112 112),Z1304,Z1304⟩,⟨Z2231,Z5637,Z2231,Z2231⟩,⟨Z2942,(R Z6736 u24 24),Z2942,Z2942⟩,⟨Z3849,(R (R Z7670 u24 24) u108 108),Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35042 ok35042)
