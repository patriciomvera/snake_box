import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1144001175226941470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770662473870) (lf 138000521560072) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 8781587009179482718228) (lf 16040911023) (lf 16040911023))) (node (node (lf 13356032135) (lf 963857187447791646) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 9298239969427482083368) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827027) (lf 16845684774) (lf 1827027) (lf 1827027)) (node (lf 136905641205973) (lf 140749300875302) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 117658683621440) (lf 44531361882121) (lf 44531361882121)) (node (lf 135252212498582) (lf 9150539919346505515054) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925283) (lf 16846340214) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 140753863868472) (lf 2072827) (lf 2072827))) (node (node (lf 1220745) (lf 810727102059282448) (lf 1220745) (lf 1220745)) (node (lf 12027664485213765386246) (lf 1144024264971190336) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608430249) (lf 1071953477733564428) (lf 128108608430249) (lf 128108608430249)) (lf 3326223))) (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 9372026940224896368670) (lf 97318121824393) (lf 97318121824393)) (node (lf 1080987069898621072) (lf 138000521592844) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363505) (lf 11812388886) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 110512261111941) (lf 1080956277062393896) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849705) (lf 819749694476828716) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101305045) (lf 138004279984232) (lf 15101305045) (lf 15101305045)) (node (lf 66528440148023) (lf 1441848) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548443) (lf 1008905279020466228) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 127556637229126) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843345) (lf 1134986279256588304) (lf 1843345) (lf 1843345)) (node (lf 57729796874311) (lf 1117024657037197376) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052578913616040) (lf 7674521152677973508110) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 7379508369780556333096) (lf 11745452171) (lf 11745452171)) (node (lf 121510330671253) (lf 1044920335231418382) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464106941382832) (lf 134150485868566) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3020038157) (lf 963865983540813870) (lf 3020038157) (lf 3020038157)) (node (lf 8929043885775664726162) (lf 8855392013067104190508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 17114587295) (lf 17181925432) (lf 17114587295) (lf 17114587295)) (node (lf 140204310421719) (lf 140751448440912) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136283283) (lf 963886874261880899) (lf 117110136283283) (lf 117110136283283)) (node (lf 1040449) (lf 12214337590) (lf 1040449) (lf 1040449)) (node (lf 7449927719) (lf 936823494652919816) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751841) (lf 1153051260938453072) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905692598437) (lf 6420223629252828135454) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455598217) (lf 9372026963314640552008) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091621) (lf 1098956382189060110) (lf 139104396091621) (lf 139104396091621)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 1134999473396121640) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068487) (lf 1130531059885998102) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867061) (lf 108862657576996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96216999387271) (lf 954870335600754742) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 8855256906177794457646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 942181) (lf 1130533262130511942) (lf 942181) (lf 942181)) (node (lf 66528440295481) (lf 140750642249784) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671546503) (lf 756683906530738192) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 639588116658765836) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326211) (lf 1153055660595642472) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 7822203200455068467230) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040730823) (lf 139654889193596) (lf 16040730823) (lf 16040730823)) (node (lf 13503584177088541540398) (lf 91269397528596) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843385361) (lf 1130512367248523272) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 134150351650836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 40134926016521) (lf 1144003926154002462) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971431) (lf 6641611587432091074604) (lf 131403384971431) (lf 131403384971431)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403)) (node (lf 139104664461493) (lf 107763280150566) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023080250834952) (lf 138546787147840) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524279136309) (lf 9372026949020989390894) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 1130534363923857512) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 114362363281476) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 9297969740255699828752) (lf 1269899) (lf 1269899)) (node (lf 14430052551) (lf 16107044928) (lf 14430052551) (lf 14430052551)) (node (lf 136904835899593) (lf 936825693676175372) (lf 136904835899593) (lf 136904835899593)) (lf 3522833))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 774711499179786280) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295916691) (lf 16845471756) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856689) (lf 10066788374) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13490266249) (lf 1144021519011135528) (lf 13490266249) (lf 13490266249)) (node (lf 132503030800529) (lf 8264961094718503436332) (lf 132503030800529) (lf 132503030800529)) (node (lf 1826911) (lf 138005219508342) (lf 1826911) (lf 1826911)) (node (lf 113039213253971786519461942) (lf 17181311032) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (node (lf 2056371) (lf 109963242962996) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 792723703497785352) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099734106334) (lf 17181491270) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351843) (lf 117657408552976) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 1144052852273938496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9297969753449839362088) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 1130493676355878932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 79174300680324) (lf 900827139937992756) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864341) (lf 9372062976718496792620) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585320401457348688) (lf 13154607172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323383) (lf 16376004724) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 1080981571400237142) (lf 117110136283269) (lf 117110136283269)) (node (lf 385055) (lf 1080963973643763766) (lf 385055) (lf 385055)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (node (lf 1157564759124410608) (lf 130857453863016) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 99517413499013) (lf 92369580261406) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 131955623329876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135039063399416036) (lf 108861181181966) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277113))) (node (node (node (lf 4764852231) (lf 963877532305375248) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 9371846801737359360040) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 1130494776941264932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582258228) (lf 8560226089090658467876) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 96217938911371) (lf 1080963977066709046) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 900815587818078254) (lf 31339772698647) (lf 31339772698647)) (node (lf 106994141370981130044981282) (lf 13959913552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1693419988264484920) (lf 13959299128) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14429642887) (lf 9371702673355143708688) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115941660810297348) (lf 9298113876334496874550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 7674521151578461880332) (lf 66527500509225) (lf 66527500509225)) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 7822230222052832739358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040681671) (lf 9298276022413756923988) (lf 16040681671) (lf 16040681671)) (node (lf 132507192090799) (lf 1062946279015677972) (lf 132507192090799) (lf 132507192090799)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 138549069316126) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948553) (lf 1044920334828765192) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171728) (lf 90170020102166) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9740205152082650513412) (lf 819747502097350696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071953480082866342) (lf 8855220876281263800364) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9224371956932425629850) (lf 11812429880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618513076) (lf 114360350015526) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542185) (lf 819754092523339828) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719085) (lf 130855037943876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 19059671052) (lf 100065222246416) (lf 19059671052) (lf 19059671052)) (node (lf 15503909063) (lf 1008922871206674496) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803241) (lf 108861046964236) (lf 136905372803241) (lf 136905372803241)) (lf 3211543))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957412) (lf 6715398561528040243240) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1744981) (lf 1130538755796418572) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 8560181045397803286550) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 109962706092076) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101321431) (lf 138002668585016) (lf 15101321431) (lf 15101321431)) (node (lf 136905775538391) (lf 1098987172541661254) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (node (lf 1126003272882405530) (lf 123157382692916) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 9003074085041038983332) (lf 7305658325498614562824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1148555360443678942) (lf 127557308317776) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 138548129792016) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023240) (lf 138551887888456) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68727060930667) (lf 891809492772634638) (lf 68727060930667) (lf 68727060930667)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 1351139264859242508) (lf 8855256902879259574312) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1761367) (lf 1130538756333289492) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1044931881579905060) (lf 16577880243) (lf 16577880243))) (node (node (lf 94567664820356) (lf 963869282075697204) (lf 94567664820356) (lf 94567664820356)) (node (lf 134702322573477) (lf 9150395804158429397038) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101321425) (lf 1130534361507938372) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363702) (lf 1071984266475061352) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30238650327047) (lf 1135043458626453624) (lf 30238650327047) (lf 30238650327047)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 114358336749576) (lf 16577847527) (lf 16577847527)) (node (lf 1157563659344281824) (lf 130857722298476) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6641602578041397330052) (lf 9297915704756752678942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249731208) (lf 131956428636256) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598572) (lf 114358739402766) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 878294296917508126) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 136350717116456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 778333) (lf 140748495478820) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 17181212708) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671480967) (lf 1135007172595253302) (lf 10671480967) (lf 10671480967)) (node (lf 11437512781245968597014) (lf 116559910174766) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1876163) (lf 1130534362313244752) (lf 1876163) (lf 1876163)) (node (lf 141303956300009) (lf 15570108472) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118209782145171) (lf 783705504295010320) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907571875973) (lf 8855446061760190873654) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751456828358694338600) (lf 792724803277864972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178761)) (node (node (lf 127005338443943) (lf 100066161770526) (lf 127005338443943) (lf 127005338443943)) (node (lf 14966907023) (lf 9372081019704308629600) (lf 14966907023) (lf 14966907023)) (node (lf 17114734831) (lf 7305793440084505690132) (lf 17114734831) (lf 17114734831)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 9298113863140357341214) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16174948497) (lf 1130538755527983112) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363565) (lf 91269531746326) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490004103) (lf 11275624488) (lf 13490004103) (lf 13490004103)) (node (lf 97318524526761) (lf 810742495222071340) (lf 97318524526761) (lf 97318524526761)) (node (lf 794717) (lf 138002669371472) (lf 794717) (lf 794717)) (node (lf 9298276040562678857908) (lf 134151559610406) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9731940489) (lf 1144024269602144328) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364200) (lf 9297978767246163886132) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131228) (lf 1153052359644790852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966579351) (lf 9664200720) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1144030862041055296) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 17181016076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915941000) (lf 9297942731852075089960) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12544308438262509879316) (lf 85221681070094) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464107210014928) (lf 114359276273686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13624270987) (lf 107214061174830) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 136350985551916) (lf 16308936883) (lf 16308936883)) (node (lf 17114587351) (lf 138004279394360) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 1062963873080770640) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704687637) (lf 16913031292) (lf 5704687637) (lf 5704687637)) (node (lf 138551150149804) (lf 139650057355316) (lf 138551150149804) (lf 138551150149804)) (node (lf 7047274567) (lf 936845488643768328) (lf 7047274567) (lf 7047274567)) (node (lf 141304358969585) (lf 135253889826896) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88255274414891845003001860) (lf 9371900831738748370960) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 9150548940839411433544) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590572) (lf 882783596854050830) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 878294295977984016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 954855485616947240) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856248672278) (lf 1130511268676403222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867123) (lf 11006312484) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9961448981879765196810) (lf 900819991971561526) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 846776247694688404) (lf 7379517380278345973806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17248821469) (lf 140754334285892) (lf 17248821469) (lf 17248821469)) (node (lf 9372058511608756486326) (lf 140753327489132) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044239291965446) (lf 86871082516496) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1614019) (lf 9298059833138968330294) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1153049057083326472) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 17181868148) (lf 3219847) (lf 3219847))) (node (node (lf 8412526040113556504708) (lf 7822194193255813709854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415751) (lf 136355548954736) (lf 14027415751) (lf 14027415751)) (node (lf 69826572574767) (lf 135249460641806) (lf 69826572574767) (lf 69826572574767)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9150539916047970631720) (lf 1433647) (lf 1433647)) (node (lf 1810643) (lf 137999849816102) (lf 1810643) (lf 1810643)) (node (lf 134706483601589) (lf 11812519974) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 1335360) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 136351119769646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (node (lf 140754200477940) (lf 2097208) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7896026205551422750854) (lf 9150368766067990708240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026930679425286276) (lf 9372026953419035902006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 936845488912203788) (lf 132506789404873) (lf 132506789404873)) (lf 3326217)) (node (node (lf 6715398561535624495238) (lf 9371765731446508404766) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999913480043151502) (lf 1130481580922486792) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203773485231) (lf 9002902902068126203924) (lf 140203773485231) (lf 140203773485231)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 109961766567966) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 85221278416904) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 9002947938064399990804) (lf 17114718383) (lf 17114718383))) (node (node (lf 1122313) (lf 963877533244899358) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 9372026945722454507560) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827019) (lf 1044926383417786406) (lf 1827019) (lf 1827019)) (node (lf 136905641205941) (lf 936839987327336486) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 117653516083264) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107986125593821334) (lf 9371900848231422787630) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 2097307) (lf 1990851) (lf 1990851)) (node (lf 2089211) (lf 140753998102584) (lf 2089211) (lf 2089211))) (node (node (lf 10067542152) (lf 98965710602256) (lf 10067542152) (lf 10067542152)) (node (lf 12027736542807803314182) (lf 14227767360) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803301) (lf 140749300662284) (lf 136905372803301) (lf 136905372803301)) (lf 3408145))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 9298275992726942973982) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839167571) (lf 1130512367516958732) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 1107982275423682582) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11342585993) (lf 1116999921246863400) (lf 11342585993) (lf 11342585993)) (node (lf 132503030849681) (lf 7379517379178834346028) (lf 132503030849681) (lf 132503030849681)) (node (lf 16980386013) (lf 138004548419692) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260759) (lf 127555160834104) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11879456905) (lf 14362894422) (lf 11879456905) (lf 11879456905)) (node (lf 2056381) (lf 1116991671687970868) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 1153002877594271752) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 130855172161606) (lf 2089087) (lf 2089087))) (node (node (lf 15033680016) (lf 1143993478645547024) (lf 15033680016) (lf 15033680016)) (node (lf 44535120453641) (lf 1135039055815114816) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 82472901722126) (lf 7449976939) (lf 7449976939)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 98967321215016) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818463007429755056) (lf 135249997512726) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 95117487743115) (lf 819754099167117364) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 9150539918246993887276) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 140204310421687) (lf 15570698344) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147925125) (lf 963886881576763476) (lf 12147925125) (lf 12147925125)) (node (lf 450607) (lf 954863182198341686) (lf 450607) (lf 450607)) (node (lf 7986798663) (lf 9127264264) (lf 7986798663) (lf 7986798663)) (node (lf 141304224686305) (lf 9076870055333542608976) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 99517145063557) (lf 6715371534432717832222) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 9372062992111659581512) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 140747018272782) (lf 132507057823917) (lf 132507057823917)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 109962437656616) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804116066455) (lf 1130537656955863062) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 8781541981979301953572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 963870381587324982) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319459988) (lf 9150404811357684154414) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 876647) (lf 1130534361642156102) (lf 876647) (lf 876647)) (node (lf 66528306077753) (lf 13288128568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282224791) (lf 7379454313390888255504) (lf 12282224791) (lf 12282224791)) (node (lf 46734143692805) (lf 139650191573046) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642313) (lf 1152999579327774732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 1153056760107286632) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 8264925058224903012382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382927) (lf 9150666041026793046100) (lf 14027382927) (lf 14027382927)) (node (lf 13503584176538450182190) (lf 882802293920530452) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192721) (lf 1130517864806744072) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 17181081620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9740061023700435124228) (lf 878296496611885096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384971407) (lf 6715398563727063498796) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728667) (lf 1130537658029604902) (lf 1728667) (lf 1728667)) (node (lf 139104664330421) (lf 1153029267886997542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 139648916504640) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 9298276001523035996206) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 1130538761970434152) (lf 7315726437) (lf 7315726437)) (node (lf 208915598835804) (lf 1153035866970128452) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 19059081228) (lf 9371756716550672252944) (lf 19059081228) (lf 19059081228)) (node (lf 15503794375) (lf 16643981376) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 9395699724) (lf 136904835899561) (lf 136904835899561)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 94569274638376) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309215443) (lf 1130531059214909452) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347153) (lf 107762206408726) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7379454313395251101828) (lf 819749701120606252) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 797232803100295312) (lf 11543248940) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510338135) (lf 17181925552) (lf 6510338135) (lf 6510338135)) (node (lf 113038991888536552793096246) (lf 13154779204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7674638247921714299016) (lf 16107462768) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1400987) (lf 8265042163909842763828) (lf 1400987) (lf 1400987)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845)) (node (lf 1153061709118619886) (lf 8781695123058330501190) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 7305658328797149446158) (lf 16040943787) (lf 16040943787)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 7379517376979811090472) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098995421161226388) (lf 137998641856532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662547) (lf 1153012775078117412) (lf 16443662547) (lf 16443662547))) (node (node (lf 774698310208405636) (lf 12080930868) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 6715425586424339398702) (lf 64324987297813) (lf 64324987297813)) (node (lf 193520556818512) (lf 16845930564) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310192311) (lf 16510222454) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087049461892) (lf 1144031966183538774) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1040431) (lf 1116992771199598646) (lf 1040431) (lf 1040431)) (node (lf 16577798375) (lf 1153029265873731592) (lf 16577798375) (lf 16577798375)) (node (lf 1157564759124410592) (lf 134155988795496) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229502117) (lf 7822176178857304195102) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 136353669906516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368016167084) (lf 8560181040999756775438) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 1008895936393117712) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 116559507521576) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 137999715598372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434528969722038816768052) (lf 8781587017975575740452) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671480971) (lf 1080963973643788342) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 11677466670) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892581) (lf 16846028880) (lf 1892581) (lf 1892581)) (node (lf 1693419988130267192) (lf 1044949469739221048) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14429905047) (lf 94567664025616) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 9371900852629469298742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820872) (lf 792723703766220812) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 9150395795362336374814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729743) (lf 9372062998708729348180) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735783) (lf 1098975076034707476) (lf 140203907735783) (lf 140203907735783)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 139648580960286) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027399313) (lf 1130531058946473992) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792662138960) (lf 792724803948953622) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9740205152083120300038) (lf 92369916002344) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071953480082866318) (lf 9150368781461153497132) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1810525) (lf 16845766712) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618382004) (lf 8560226090190170095654) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 97316511015049) (lf 954873085252239432) (lf 97316511015049) (lf 97316511015049)) (node (lf 66524816023605) (lf 7379517383576880857140) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693637) (lf 140754334695542) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719069) (lf 134153572876356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302559) (lf 7822239221555506102288) (lf 1302559) (lf 1302559)) (node (lf 14430036103) (lf 1080980466318344256) (lf 14430036103) (lf 14430036103)) (node (lf 132506789159081) (lf 114358605185036) (lf 132506789159081) (lf 132506789159081)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 7379481348182792060968) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 64327135043605) (lf 1130494775464869902) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 8707754997987748134934) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476770955) (lf 963864884029186092) (lf 11476770955) (lf 11476770955)) (node (lf 1080961228892078224) (lf 9371846803936382615596) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1843423) (lf 1269816) (lf 1843423) (lf 1843423)) (node (lf 136905775538359) (lf 140750777352262) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 131953475846196) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 129756331606096) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 29140078370853) (lf 139647641436176) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 139651399532616) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 936845489046421518) (lf 68727060930605) (lf 68727060930605)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9371765736944066543656) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426781003847) (lf 140747891441684) (lf 65426781003847) (lf 65426781003847)) (node (lf 16309182643) (lf 1062946280089419812) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 9297969756748374245422) (lf 103915996881045) (lf 103915996881045)) (node (lf 17248821471) (lf 1130537660042870852) (lf 17248821471) (lf 17248821471)) (node (lf 9372063017957968232630) (lf 140753059053672) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10256777031044682629126) (lf 1144052856904466556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 581699) (lf 7896107283534492270646) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1153035862943596552) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 17181802604) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855906) (lf 9371702681051725103134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925323) (lf 136354475212896) (lf 1925323) (lf 1925323)) (node (lf 1135039063399366828) (lf 1153035863346249742) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 783715955963707422) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 138549740404776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 778323) (lf 140754334023716) (lf 778323) (lf 778323)) (node (lf 136905641320629) (lf 1153049058962374692) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 1144021519950659638) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 117659421818926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (node (lf 141303956283625) (lf 15972810808) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100615985488007) (lf 95667175669776) (lf 100615985488007) (lf 100615985488007)) (node (lf 125908377182341) (lf 9150593966940080570422) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807751488355205487591464) (lf 747674507715854348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211529)) (node (node (lf 127005875314855) (lf 7822239229252087496734) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040648847) (lf 9298276037806919712880) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 107762072190996) (lf 140203907735727) (lf 140203907735727)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 9371909846634584522782) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353737) (lf 140754333794312) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 96767090032662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731907717) (lf 13087604776) (lf 9731907717) (lf 9731907717)) (node (lf 97318524526737) (lf 98967589650476) (lf 97318524526737) (lf 97318524526737)) (node (lf 8389369941) (lf 1441947) (lf 8389369941) (lf 8389369941)) (node (lf 2023543) (lf 17181229094) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 14227767331) (lf 97316510998665) (lf 97316510998665)) (node (lf 11511308769138242404392) (lf 900818886352961588) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6778560549) (lf 1152998479547695112) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131196) (lf 1153055658179723332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999886538786652302) (lf 954842291477413904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 1117010363385823296) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855486620552901755048) (lf 81373390077966) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3277175) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 9371729708147047514152) (lf 11745468587) (lf 11745468587)) (node (lf 134704470319301) (lf 137998239203342) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014896) (lf 127553416003606) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 14967038111) (lf 138005084799032) (lf 14967038111) (lf 14967038111)) (node (lf 136905775440087) (lf 1071971072335528016) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10182981059645083369476) (lf 17046986878) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532535) (lf 9298113875234985246772) (lf 532535) (lf 532535)) (node (lf 7047274535) (lf 11812274184) (lf 7047274535) (lf 7047274535)) (node (lf 141304358969569) (lf 17181573200) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274414894044026257412) (lf 9298275985030361579536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 9371909869724328706120) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091627) (lf 891790796243009550) (lf 139104396091627) (lf 139104396091627)) (lf 3457321))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 1008898681950699560) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804116164807) (lf 1130512368188047382) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 140748494667812) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9961448981879765196806) (lf 900827140072210486) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1098981675319574692) (lf 100067235512366) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17248821457) (lf 13288824902) (lf 17248821457) (lf 17248821457)) (node (lf 2039929) (lf 140753461706862) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 7822131135164449013776) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1153052355618258952) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 17181884534) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 9150359766565317345310) (lf 1368103) (lf 1368103)) (node (lf 16040730827) (lf 139654083887216) (lf 16040730827) (lf 16040730827)) (node (lf 13503584177088541573222) (lf 17181032462) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 9298113868637915480104) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 139104933028069) (lf 1044931881714122790) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 548928) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617260679318) (lf 138550143057966) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892515) (lf 16846258284) (lf 1892515) (lf 1892515)) (node (lf 136905708437736) (lf 140753058463800) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1237141) (lf 9297942718657935556624) (lf 1237141) (lf 1237141)) (node (lf 8412670170696942895236) (lf 13422362688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404841) (lf 11812306956) (lf 132506789404841) (lf 132506789404841)) (lf 3162383)) (node (node (lf 8486322024707362447522) (lf 10603724830) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071971074081079438) (lf 1130485978969063432) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943791) (lf 1153030366190682132) (lf 16040943791) (lf 16040943791)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 9298059819944828796958) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192777) (lf 137997836550152) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 127553281785876) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 22541129293831) (lf 1116982328389730334) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403519221903) (lf 9298275998224501112872) (lf 131403519221903) (lf 131403519221903)) (node (lf 2056415) (lf 1130531060959739942) (lf 2056415) (lf 2056415)) (node (lf 136905641074869) (lf 11140530214) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1225023080250851340) (lf 131952334995520) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 9371954891426951331886) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 2097403) (lf 1990819) (lf 1990819)) (node (lf 2056435) (lf 108864805060676) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 7822230214356251344912) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 14362001472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 882782497342423052) (lf 132506789388489) (lf 132506789388489)) (lf 3457297))) (node (node (node (lf 1335435) (lf 3309933) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 6641602578033813061672) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 1130517865075179532) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 140749300744214) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13490069641) (lf 1135014319756378152) (lf 13490069641) (lf 13490069641)) (node (lf 132503030833321) (lf 100067101294636) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980353237) (lf 138004682637422) (lf 16980353237) (lf 16980353237)) (node (lf 69826975031351) (lf 129754184122424) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14026940553) (lf 15033720928) (lf 14026940553) (lf 14026940553)) (node (lf 1466539) (lf 1135006070465888308) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 6124994647185017716744) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953199) (lf 134153707094086) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1135043453861691456) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1153003977508569102) (lf 16040960235) (lf 16040960235)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 7822230227550390878248) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653364932) (lf 1130533258372415502) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1990771) (lf 17181098006) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 98966985769012) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 9298113870836938735660) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401457348688) (lf 936856485035114564) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805995245751) (lf 15839133804) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295408773) (lf 1008922877850550356) (lf 14295408773) (lf 14295408773)) (node (lf 450591) (lf 963870381587300406) (lf 450591) (lf 450591)) (node (lf 7986798631) (lf 140746615619592) (lf 7986798631) (lf 7986798631)) (node (lf 141303956250849) (lf 1153052360450097232) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 125906229469349) (lf 756691603112132638) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 9372081006510169096264) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091565) (lf 107761669537806) (lf 139104396091565) (lf 139104396091565)) (lf 3178809))) (node (node (node (lf 1543626759) (lf 954842291477438480) (lf 1543626759) (lf 1543626759)) (node (lf 130304812916909) (lf 8855337967672552390696) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108007568553951430) (lf 1130538756467507222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 1153030367264423972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671497359) (lf 963877534855512118) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 9297978763947629002798) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 1130538759688732742) (lf 942183) (lf 942183)) (node (lf 1693419988264583272) (lf 1071965570347876408) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14429708439) (lf 92368640737296) (lf 14429708439) (lf 14429708439)) (node (lf 11953940565910847266882) (lf 8265096208204882935862) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642281) (lf 7231790286609372577804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3416479) (lf 1153052362329145452) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952419553314) (lf 810734798640676894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14966988943) (lf 9298239993616737894484) (lf 14966988943) (lf 14966988943)) (node (lf 140203907735787) (lf 11812372500) (lf 140203907735787) (lf 140203907735787)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3539297) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 131951999451166) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884049936) (lf 10402988040) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129856913489) (lf 1153055654958497812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9740205138888510980100) (lf 783718705078321192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056395) (lf 1130538757541249062) (lf 2056395) (lf 2056395)) (node (lf 134705544077493) (lf 108862791794726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956877) (lf 13423108168) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 9372062977818008420398) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 140754334580840) (lf 7852597349) (lf 7852597349)) (node (lf 208915598770268) (lf 127556503011396) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 156136825323532) (lf 819734301314039824) (lf 156136825323532) (lf 156136825323532)) (node (lf 13490512007) (lf 16912449600) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 1044912086343680012) (lf 128108474212521) (lf 128108474212521)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 9150359772062875484200) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430134419) (lf 1130533258238197772) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 7674737329858134196246) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1138699) (lf 94568939257900) (lf 1138699) (lf 1138699)) (node (lf 1080961229026328744) (lf 954857684640202796) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8523620447) (lf 138001863180344) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971785714155574) (lf 140750643134532) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 9150485879449511854132) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 1153011673687425032) (lf 16443547813) (lf 16443547813)) (node (lf 1153061709118619870) (lf 1153049061244076102) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 131954818023496) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 91268994875406) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 164929764360204) (lf 100066832859176) (lf 164929764360204) (lf 164929764360204)) (node (lf 9003002017000365523092) (lf 16845537300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 96768029556772) (lf 16443662515) (lf 16443662515))) (node (node (lf 94567664820362) (lf 12080144436) (lf 94567664820362) (lf 94567664820362)) (node (lf 1387172460663054356) (lf 98967723868206) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 193520556802128) (lf 1130531062973005892) (lf 193520556802128) (lf 193520556802128)) (node (lf 135805189939383) (lf 2097328) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 1040415) (lf 1135007169977516086) (lf 1040415) (lf 1040415)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863)) (node (lf 1157564759124345056) (lf 135255500439656) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125905692565637) (lf 8855193846986918133790) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044945627757707400) (lf 138552693194836) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152620) (lf 8707754993589701623822) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 1008913528579162128) (lf 4764917767) (lf 4764917767)) (node (lf 6936768500368374268044) (lf 123156577386536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553853078) (lf 16845668388) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187076642734132) (lf 127554355527716) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 1008901980485582894) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925349) (lf 1130531063778312272) (lf 1925349) (lf 1925349)) (node (lf 141303956300021) (lf 1071971067906097208) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100615985488019) (lf 6641611572038928285712) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377215173) (lf 8855401025763917086774) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487820840) (lf 738667308461096972) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567)) (node (node (lf 100617059377319) (lf 9297969747952281223198) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040681615) (lf 9150666042126304673878) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 936830091722686484) (lf 16175194343) (lf 16175194343)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 8855392005370522796062) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079633) (lf 1130533257969762312) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792527921232) (lf 7305658333195195957270) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9740205152083120300036) (lf 107213658521640) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071953480082833550) (lf 9297942734051098345516) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510321749) (lf 138001864065092) (lf 6510321749) (lf 6510321749)) (node (lf 9150688575524852891828) (lf 127554489745446) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 114908697059465) (lf 963880284506996808) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279119913) (lf 100067638165556) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693605) (lf 792710509358055432) (lf 7315693605) (lf 7315693605)) (node (lf 141304224653533) (lf 135253084520516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1288081172555022350) (lf 9150404794865009737744) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 15503777927) (lf 1117009263874179136) (lf 15503777927) (lf 15503777927)) (node (lf 136904835670185) (lf 1153035863212032012) (lf 136904835670185) (lf 136904835670185)) (lf 3293463))) (node (node (node (lf 2483101701) (lf 3195253) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 95668786282536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308438262509879364) (lf 96767426281486) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132506789224625) (lf 8781541974282720559126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624254603) (lf 810743594935025710) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 17114603743) (lf 2056248) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672231) (lf 13960085584) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 136351522422836) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 1153012773199069192) (lf 7449944167) (lf 7449944167)) (node (lf 141304359002353) (lf 130855843250256) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88253503491431971867082756) (lf 9150539902853831098384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 8265096218100487585864) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314408036) (lf 11812323342) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 900812289283194920) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 140749300858916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603766799) (lf 100066497396790) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 9371756733043346669614) (lf 134702859460773) (lf 134702859460773)) (node (lf 141302345474257) (lf 1130538759554515012) (lf 141302345474257) (lf 141302345474257)) (node (lf 9150697582724241866934) (lf 1071986465498316908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256777044239291965458) (lf 6641539514444890226704) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 614467) (lf 8855337975369133785142) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 17181818990) (lf 3187075) (lf 3187075))) (node (node (lf 8412490009117514285188) (lf 7379472335485979164702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663115) (lf 138553498501216) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 878301993499017246) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 139649252048936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1558297154291384394) (lf 138000521805862) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 139104664576213) (lf 96768163774502) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745353871) (lf 109955995164736) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418983) (lf 123156980039726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 140754334384208) (lf 1925351) (lf 1925351)) (node (lf 1153058410315284712) (lf 16375513144) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118208171532423) (lf 7822203192758487072784) (lf 118208171532423) (lf 118208171532423)) (node (lf 1026937276696404162) (lf 9371954895824997842998) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751488355205353373736) (lf 7674593209172499939340) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260681)) (node (node (lf 100617059360903) (lf 7896026205547059920926) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040845455) (lf 9372063014101892137072) (lf 16040845455) (lf 16040845455)) (node (lf 16175194287) (lf 108861583835156) (lf 16175194287) (lf 16175194287)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 9371954882630858309662) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085524113) (lf 1130481581190922252) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 891809493309505558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11342520453) (lf 954870334661230632) (lf 11342520453) (lf 11342520453)) (node (lf 132503030849709) (lf 7822230229749414133804) (lf 132503030849709) (lf 132503030849709)) (node (lf 761941) (lf 2056368) (lf 761941) (lf 761941)) (node (lf 69827109511255) (lf 1153049059096592422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697043081) (lf 14227767363) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548467) (lf 12080119860) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 792711608869699592) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345000124) (lf 1153056757691367492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302673) (lf 1008885487811166224) (lf 1302673) (lf 1302673)) (node (lf 57729259987013) (lf 1117015860944044096) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 6124994650483552600078) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 6715425583125804515368) (lf 11611234443) (lf 11611234443)) (node (lf 117112149942421) (lf 882790748645785614) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 129752439291926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 139649520484396) (lf 16308953267) (lf 16308953267)) (node (lf 2089183) (lf 138005219033144) (lf 2089183) (lf 2089183)) (node (lf 136905775440055) (lf 1098992670099800144) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12147925139) (lf 17046683715) (lf 12147925139) (lf 12147925139)) (node (lf 532527) (lf 9298276004821570879540) (lf 532527) (lf 532527)) (node (lf 7986864231) (lf 1044931879700856840) (lf 7986864231) (lf 7986864231)) (node (lf 141304358904033) (lf 8781695128555888640080) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 99517413531813) (lf 9372062961325334003728) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 9298167929425630068808) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 936826793187803150) (lf 132507057873069) (lf 132507057873069)) (lf 3391789))) (node (node (node (lf 1006706695) (lf 89619861864464) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 1080956277062369320) (lf 103915728511141) (lf 103915728511141)) (node (lf 118211661586583) (lf 10403102742) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 107763145932836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96216999387275) (lf 12215148598) (lf 96216999387275) (lf 96216999387275)) (node (lf 1098981675319574676) (lf 7896026214343152943150) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1153045214564942032) (lf 16845946950) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 66528440393833) (lf 140753864360052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 6641584550441164013584) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1153055654153191432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 1153051262549065832) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 6715398556030482104350) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415695) (lf 138555109113976) (lf 14027415695) (lf 14027415695)) (node (lf 13503521126143666995246) (lf 82473304375316) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 9150593959243499175976) (lf 97318524510375) (lf 97318524510375)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 139104933028053) (lf 1098975077242667046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898509) (lf 1597504) (lf 44531361898509) (lf 44531361898509)) (node (lf 135252212596902) (lf 139649654702126) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990891) (lf 16846274670) (lf 1990891) (lf 1990891)) (node (lf 140754200477928) (lf 140753326932024) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10134659209) (lf 9371729694952907980816) (lf 10134659209) (lf 10134659209)) (node (lf 1026937276495052932) (lf 1080973869248479296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915977) (lf 1044931879969292300) (lf 136904835915977) (lf 136904835915977)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 1008893184392560670) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065159822) (lf 747682759421771784) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 114359142055956) (lf 17114718439) (lf 17114718439)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 1130511267736879112) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 130851816718356) (lf 1974385) (lf 1974385))) (node (node (lf 40133315338247) (lf 1135014319085289502) (lf 40133315338247) (lf 40133315338247)) (node (lf 96218744414351) (lf 9372062974519473537064) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (node (lf 139104664461525) (lf 140748628885542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225023080250851336) (lf 131948912074816) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772813353) (lf 9150666020136072118318) (lf 31339772813353) (lf 31339772813353)) (node (lf 8929278100447367282850) (lf 1130533264412213352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056427) (lf 1153030369411907652) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 9150395787665754980368) (lf 1269907) (lf 1269907)) (node (lf 12027736550504384708614) (lf 15033172032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 891789696731381772) (lf 132506789388457) (lf 132506789388457)) (lf 3490065))) (node (node (node (lf 1597579) (lf 3211631) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 6715389554328785485864) (lf 97318121808009) (lf 97318121808009)) (node (lf 16309199059) (lf 10403020812) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 891795194289520662) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 110512261177481) (lf 1144006675268616232) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030833297) (lf 7822239236948668891180) (lf 132503030833297) (lf 132503030833297)) (node (lf 138553499295956) (lf 138005085290612) (lf 138553499295956) (lf 138553499295956)) (node (lf 113039213253971786519593014) (lf 135251742343224) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 114910844559497) (lf 15033172035) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466523) (lf 1144013269854847028) (lf 1466523) (lf 1466523)) (node (lf 15906676933) (lf 7305586267904576503816) (lf 15906676933) (lf 15906676933)) (node (lf 141304358953183) (lf 135253218738246) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1144050653250650176) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 7305649321597894688782) (lf 15906726091) (lf 15906726091)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 9150395800859894513704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990909030104334484) (lf 140754333843470) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 792724804888477732) (lf 7986913395) (lf 7986913395))) (node (node (lf 774698310208405636) (lf 98960543318068) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 9371954890327439704108) (lf 64325255864357) (lf 64325255864357)) (node (lf 193520556818524) (lf 1130517868833275972) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204310323415) (lf 15973351534) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295670933) (lf 1080981565829988419) (lf 14295670933) (lf 14295670933)) (node (lf 1040439) (lf 1008906378532094006) (lf 1040439) (lf 1040439)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (node (lf 9482770506747171700960) (lf 129757942218856) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 125905424130181) (lf 7379454321087469649950) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044949476249747652) (lf 123159530176596) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 8560172033800502018062) (lf 139104127590573) (lf 139104127590573)) (lf 3211577))) (node (node (node (lf 2617368583) (lf 963849490866397200) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 9298059825442386935848) (lf 103915460010125) (lf 103915460010125)) (node (lf 999917328870719638) (lf 140754333909014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389300) (lf 114360215797796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 1008906383028650038) (lf 11745239183) (lf 11745239183)) (node (lf 3825655847) (lf 9371765740242601426990) (lf 3825655847) (lf 3825655847)) (node (lf 843811) (lf 140754334302278) (lf 843811) (lf 843811)) (node (lf 1693419988264583224) (lf 140750776483896) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12282159239) (lf 9150341744470226436112) (lf 12282159239) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 8855392018564662329398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 7674512144379207122956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3449251) (lf 1153056760912593012) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 98966650126366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730767) (lf 9372026969911710318676) (lf 16040730767) (lf 16040730767)) (node (lf 16175194347) (lf 1044931880506163220) (lf 16175194347) (lf 16175194347)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 136350046027806) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206729) (lf 16845438984) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 7305649325995941199894) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79791760605864921497911300) (lf 810740302842593320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792729753094504590) (lf 7822203208151649861676) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1663131) (lf 140754334040102) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513108) (lf 1153030367398641702) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 97316511015053) (lf 13422362691) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524279136297) (lf 9372080992216517935150) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258181) (lf 1130537662727225452) (lf 7047258181) (lf 7047258181)) (node (lf 1711436585663037532) (lf 129755526299716) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 19059671060) (lf 7379517363785671557136) (lf 19059671060) (lf 19059671060)) (node (lf 127008023060679) (lf 17046683712) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 9371720700947792756776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8929188018558074372242) (lf 1130537656284774412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057660081) (lf 108861718052886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1006739467) (lf 11544059948) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026328720) (lf 1116987273641459756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510338079) (lf 138001997414456) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672243) (lf 13288996934) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14161191059) (lf 16107724912) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 9371846808334429126708) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 792724803009429512) (lf 15369543845) (lf 15369543845)) (node (lf 1153061709118554334) (lf 9076870049835984470086) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1466531) (lf 136349106503696) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023300) (lf 136352864600136) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1941613) (lf 882802293517877262) (lf 1941613) (lf 1941613)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 164933992292364) (lf 8264961092519480180776) (lf 164933992292364) (lf 164933992292364)) (node (lf 1098999269653250196) (lf 1130537656821645332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 11812503588) (lf 16577880275) (lf 16577880275))) (node (node (lf 94567463469188) (lf 13087703092) (lf 94567463469188) (lf 94567463469188)) (node (lf 99517816152213) (lf 8855247898978539700270) (lf 99517816152213) (lf 99517816152213)) (node (lf 141302345490641) (lf 1130533261996294212) (lf 141302345490641) (lf 141302345490641)) (node (lf 9372063017957968363734) (lf 1062977067220303976) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47832446984211) (lf 1117024657037197347) (lf 47832446984211) (lf 47832446984211)) (node (lf 21475369016) (lf 1144014369366474806) (lf 21475369016) (lf 21475369016)) (node (lf 15638257831) (lf 1153030365385375752) (lf 15638257831) (lf 15638257831)) (node (lf 1157564758855909600) (lf 17181769832) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 125906229436549) (lf 9150341752166807830558) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 139652204838996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135039063399415980) (lf 9076689875064563744782) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 756694358199435294) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 131952670539816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798001593970114710) (lf 1130537657895387172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 134151425392676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911367) (lf 1116999922186387510) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 109962840309806) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 1130533262801600592) (lf 1990885) (lf 1990885)) (node (lf 136905775554793) (lf 1098992666072973368) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118208171532435) (lf 6715398548333900709904) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111478853765) (lf 9371909859828724056118) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 90169349013516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3383707)) (node (node (lf 96218610196615) (lf 819741997895434270) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040845511) (lf 9372026971011221946454) (lf 16040845511) (lf 16040845511)) (node (lf 132507192058031) (lf 9932570644) (lf 132507192058031) (lf 132507192058031)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 9150539910550412492830) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206673) (lf 1130534357481406472) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 7674593214670058078230) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342520455) (lf 900812295390167080) (lf 11342520455) (lf 11342520455)) (node (lf 1071952929991475342) (lf 9371729710346070769708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8389402717) (lf 138001998282822) (lf 8389402717) (lf 8389402717)) (node (lf 9298262528114529304756) (lf 129753513033766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879456911) (lf 1135017070347386952) (lf 11879456911) (lf 11879456911)) (node (lf 66524816023593) (lf 7822239241346715402292) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564549) (lf 630578718380752904) (lf 7852564549) (lf 7852564549)) (node (lf 139104664527069) (lf 17181474884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546511) (lf 9371765723749927010320) (lf 10671546511) (lf 10671546511)) (node (lf 8486466154191170060422) (lf 1135023662652096576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 127552744914956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957384) (lf 9150368779262130241576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12544200348022960848916) (lf 138000521609230) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419117745) (lf 9076689879462610255894) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476787339) (lf 819750794189783086) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 1827031) (lf 127553751547960) (lf 1827031) (lf 1827031)) (node (lf 140204444672215) (lf 1044949474571255888) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 96766150508552) (lf 7986815079) (lf 7986815079)) (node (lf 141304359002337) (lf 134154378182736) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274378863047984037892) (lf 9298113855443775946768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 9371900862525073948744) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144620) (lf 140749300678670) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 756694357259911184) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 11274813480) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672326) (lf 138000521674774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007157) (lf 936838887815708708) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 100060054945846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 819750793988456494) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305041) (lf 140750642962500) (lf 15101305041) (lf 15101305041)) (node (lf 9372063017957162926262) (lf 1099008063262589036) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256777044238822162438) (lf 7379409277394614468624) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 680003) (lf 9150485880549023481910) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 17180983304) (lf 16577781959) (lf 16577781959)) (node (lf 3195139) (lf 135256305746036) (lf 3195139) (lf 3195139))) (node (node (lf 8412526037914533249156) (lf 94568603549726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772246155) (lf 139653010145376) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574827) (lf 130851414065166) (lf 69826572574827) (lf 69826572574827)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 107212987432990) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 8855392010868080934952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827037) (lf 91269867438118) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 936845490657034278) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6420178585566483398790) (lf 109964249595968) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418967) (lf 131953073193006) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990887) (lf 15570526312) (lf 1990887) (lf 1990887)) (node (lf 1153058410315284712) (lf 16509747256) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118209782210711) (lf 8855220860888101011472) (lf 118209782210711) (lf 118209782210711)) (node (lf 954873085387358340) (lf 9150666024534118629430) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803303) (lf 96766418944012) (lf 136905372803303) (lf 136905372803303)) (lf 3293449)) (node (node (lf 127005875364007) (lf 9150404802561591132190) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978771065159878) (lf 1130480481410842632) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718443) (lf 8781541973183208931348) (lf 17114718443) (lf 17114718443)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 9150666011339979096094) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178546321) (lf 1130494775330652172) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 936845489583292438) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13490004101) (lf 1080956277062172707) (lf 13490004101) (lf 13490004101)) (node (lf 97318524493969) (lf 9371756731943835041836) (lf 97318524493969) (lf 97318524493969)) (node (lf 1024093) (lf 127555161251944) (lf 1024093) (lf 1024093)) (node (lf 69827109511223) (lf 114361021104184) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14026940557) (lf 14228676692) (lf 14026940557) (lf 14026940557)) (node (lf 1548459) (lf 954862082686713908) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 639585917635510280) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513899808129212) (lf 114362497499206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843359) (lf 1116971880478670864) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 1144037459110920256) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579047833768) (lf 7305586271203111387150) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 810740296198815784) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206597) (lf 16845488142) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107209818288) (lf 130851950936086) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1140957195) (lf 954858784151855150) (lf 1140957195) (lf 1140957195)) (node (lf 16308920467) (lf 8265096202707324796972) (lf 16308920467) (lf 16308920467)) (node (lf 1826975) (lf 17181139000) (lf 1826975) (lf 1826975)) (node (lf 136905775308983) (lf 1107999869354557520) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295408787) (lf 17047249022) (lf 14295408787) (lf 14295408787)) (node (lf 532511) (lf 900819985864589366) (lf 532511) (lf 532511)) (node (lf 7449927751) (lf 140749300629512) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751857) (lf 1153049061915164752) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 95119098552453) (lf 9372080975723843518480) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035269) (lf 9371954905720602493000) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 9529917454) (lf 139104127639725) (lf 139104127639725)) (lf 3457325))) (node (node (node (lf 1543577607) (lf 900809545336029200) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 1116985074618204200) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804116164759) (lf 16845553686) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867093) (lf 1153029267752779812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 12214362166) (lf 9731956875) (lf 9731956875)) (node (lf 1098977826827436180) (lf 8264961095818015064110) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877)) (node (lf 66528440393785) (lf 13153894456) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642899) (lf 6715371526736136437776) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 792711609138135052) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 1153052362060709992) (lf 3285391) (lf 3285391))) (node (node (lf 56628540153895) (lf 95668115193886) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966988999) (lf 139654620758136) (lf 14966988999) (lf 14966988999)) (node (lf 13503584177088541573166) (lf 90169885884436) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 954870333990141982) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 9371954888128416448552) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810587) (lf 1130517866820010022) (lf 1810587) (lf 1810587)) (node (lf 139104933028021) (lf 1107982276497424422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898505) (lf 116561319460928) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252212596886) (lf 8855392014166615818286) (lf 135252212596886) (lf 135252212596886)) (node (lf 1925315) (lf 16846323828) (lf 1925315) (lf 1925315)) (node (lf 140754200461544) (lf 140753461166136) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1237129) (lf 6715425569931664982032) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 1117002666804314176) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1062946278478807052) (lf 136904835915945) (lf 136904835915945)) (lf 3293455)) (node (node (lf 8486322021408760414342) (lf 1116979577060065310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978771065127054) (lf 1130494775062216712) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203773452463) (lf 8560226080294565445652) (lf 140203773452463) (lf 140203773452463)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p31501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xabc3ac82491545310600580011bfa399c79882c50a220c640dc8c3d9fd61f1a13ec0bb001a040402e805b1fc23ec205dc00d02023ad2006c55b00ba016c1f1800d017609f47d84aa38f4e06da13ec35b00b605ac1cb83b31b8902ee07c805b0176156c1ad816b02c63f4c1cb40bb9fa2156c02d81ab03fe0a6400680f9186a021c05e805d010630f40608aa2801b3f441f1855b03560d6c02d8da1072e0f64208800d1f6207f410d836101f202f4041805b02f6057402c802d031202ec11e82ae801b156c02d835b1b420e5c1dc841107c20f647e883e31f9a0bcc0f682f906c2021404380f9017a0174041805b02f605746ec8d9f04fa00346eb427d84fa06ac6208c4301763f64016805904ba0aca6d0cfd1017a016c6d0816b1f6136861c4816b1fb9367e6ea86e11b7d1cc638187309b3b20a43e44c3585ca0404042808700be0184031805d00b6002c0008c351b3a38b46cf8e1d1c2a0a040d5820103f213ac27a85330ab2153c10d8e371c62383c71385110dc215c440b87590f4e06dc124824b1fe638ca6cec2e500be018402e805b0f5e387c70b8da11f611ebe02f805d0f5d30d60808063186a367478f4db186b20df26cecc3500c2018c6ce8e8c9b4f0d640d480570059367661a8d9d05ca021404380f900c6017402d800b000206ac7f3820103f213ac27a85330ab2153c7f88db11b9e372c10d8da71b7614443708571102e1d643d381b70492092c6e68ff38c5e17327f8c1ab00b608042ac819701ee0f94009802302f211942128f0509f213ac1be4fe7986a3f940318c351fc70a047574fd78922135c0d14c3585ca0404030805d00b630d47d88e9105ca3f5a61ac061020230d461c8e909fbf14841ba4fcf8a4e0dd26e3c52706f930e6030805d1f9d30d6080805d186a37441408eb48f17211c3c54c3585ca016c0d5855b03fe0d6c6ce80f900ba30d414082a1044630e46208c431b8e0ecc7ef83971f8f0f641ef845d092130e6172805b0356156c0ff80bd01f2367461a82a105020d6c02e808307b20f7c61e83971fbe11747e38c3b187212427e3c55b00b60d6c041805d017a03e41728d9d186a0a0461e839708c63f1c3708dd89f8f017405e80f91b3a30d42ad82e500b6020c61e835b072e118c7f14c3d87b20a040bd835b081e0ecc61e8fc702b6068a7f1c1ab0ab607fc111829905420e2421084db0dfa133271ac511058a15c40dc8daf9fd6205a61ac2e500b606ac2ad81ff06b6017404183e31b5e30dc61a83b3072e0f641ef845d0922135c2108da3047218c46db4da38a5e015c1bc47df8ffe1f7a6cecda305ca367408080631e3e0404030805b1f623a426cecda305ca0214043805f00c2018c02d8fe31b3a38540d582010ab215542a78e371c6a38c47f38e269b3b0b946d18fe300be018402e805b1f620f8c6ce4fe3810a021c07c806100c6016c7f18fe5032e03dc01283e71fda3a3e7478fef89b6068a7f6c05b040215642a78f211fd23c8a7f5c8470f4d3fa67718f271fcf1b840064fe580c601746e44fe380c2017402d8fd79f623f3e1f18dac9b470b94080805f00c2018c02e8fd71f9a36847e787af87c6368a3b1c7630f5d3f367eb8fcd0202018402e8e911fc30a046e84fcd9fae03e405e806100c601747e68fdd1fc236ac7f1819703453f8e030806309b63a3a7f0c06300ba0a046e44fdd82f60d84030805d0106016c1ec83e31fba36b27efc4d708413f761ad81ab04fa156c0ff83970436057c02c802d1fab062405d4fcd82f63f5c1b080bd00c2018c02e808300b63f540c280f502b63f747e683cc9fbb0d84030805d0106016c1ad83d91b5a3f1e0d5827d1f8e02ec10d805900593f6e07c81a29fb309f41984fd782023ad40318eaf1fa301747e84fd581f23f4e20781a29fa30f8c6da4fcf9b3e0a0470a4fcd9f9a36aa6d0cda10502385a7e6c2231f8f06ac7e34fcb85a214b432686969f9306fc0164fc587c63f127e3c1ff0a9e156c1e647a3804605e23b7c7a30ede20042644fc587c20a4a7e1c703040215542ac87309f8315640ff4fbf835608027dec23b05320a4a7ddc0f505253ee609f814500593ede11d82929f6b3e842644fb38e0612f4301872e9f6306ac2ad8200801b14d40064faf8e6a2f523eec7dd0f1b20a43c648239072208a7d6c6490d1d3eae380871e9f53211c3ec4fa78ab607fa7d2c8010ff721543fd4fa38f0e200a3dec84b0f793e867b988029f3f1f7c3ff87ac8f8316541e8479b8f8221043cd472b8e061caa006c00d0002143c1b385711f3b1f64423881695d30d041a58ae89f3708ec1484f998a96165a2d0c4eb0da1167e2cf84eb0b41213e3cf88509063154436846119f1216cc42786110ed31da44184f97835a06bc1984f95847609ca7c9c49f1f23198438547998f9a1e1e42587988ed71dac3c34f8f837a0ccc1364f8d86ba0d7c2484f8b884611627c4c49f0b661c327c3c2b51f0b08ec19983309f07127c0c74f819ee61f327bfc273037a0ac27bec33d06762b627bdc49f0e153de6295837a901f1e943e9c8450f611db63b687d28eab1d5440784e89eef10942244f75838608d2417c6110e1a20bc7b9c84b10913dc6199826e8f3f1dac3cf4f6f818206440828f6d8f32212c3c144cd957203044d744cb8932063a238c4cd08e2132a7b5c5ad065612427b4c3d307ed) (ReplayFast.packedGroup 6 0x1242839c35b00fe118c1cb500180d640023c9c22d20e5178e0d3854104f6168c0f487930bc51aae10580610a8a1b7c35550758882060a839c61d0b35211e16486df20e12086423882087ff0d64290804b06f10fee1fd848307fd41c6105906f85d61ec4049506d8bba1e4e3dc87cb10591dd63c988290ee941ae25984dca0d3192436750678a3a169430b85cca0cb0b24219813aa0c7137c1c15061866a0b6282fc2e920693e9e0d58fa68d57024c32386ab107a1ee2227c6bf0601112e2258479089d417635f846a86f70d641bd4f2d890e120c23247d98fb2211c0378f2c8f1f21143c7505b85d207a282cc48708c9415e1ac805106f1415613c85dc84ab09540664093834e024a829c5a30b6d41460968156a09f10a4248425d85020972815d02b0fd1413602f8090a097116c24847e3896e1242236c793105211b2131ceed04c61f8a824c53f0705411e02680c8a08b1abc2835043897a1cc281ec2f506611dde3bb903d0bb541061da859a907b1f2c41e4811908e204427441ff835607fa81fc54d076a14842ce503d8ffe20aa796c7e51dd902560d380610127151479640018126000404a503ba03e172281cc6490e221a3a356c24306611aa635684e50d5140de0d3854505de07a281ac1a70a8e07a2819c2e508a21b52818c28304b940be02a8182a05b14ac1bc481f903e1ee280ec2e90dc60b243d890028ee340740484263908a1dc4048425584c60954198502b8ffe1eda814c4fd0c09409e2858570a04b15c4811c383204337fc40a501f89fa1a3a80ec7790f961fac1c1438186a60e02236c3530fce0e02235c46b090211b280dc42508d14066324852b0a0d404e80981569ef30d647bc400380be055c0018090a02f00dc0485015809a3d0a40fc7cb103e15b2809cffd0fcd40462a184550709403e7f88063103a0244806c7ff0eed402e2ab8077072d4026022810b1fa537c60d28df0a007069c8015007834e0bac10681e91c6615ca3bec8390ef940160d3820b03ce395c04850038a7601ac0f45001834e04b417481e902ae3ffe3da8ffd90521e4a171c1c302920b7e171831d05bd3fee25b838908c93e9e0408fa69ff3059425d84689fef12f42f887288d3311f423b872c8d271ae439545d38d3213bc34945cf8ba613b42e747bf90661efa7fac6610cc62e5a7f9c3ff07ee02e407b4ff18a7215c27f6c52f03b13fa621e84909fcf19243484fe58c9214ac3484fd99fb23cc27f0c4eb09da18127eecf351e62182479941b7834a00ec12581b69fb33cdc3718ee89faf02c407b4fd38162032a36bc7030e021d2a369c6d309ee1b5a75dceb91d76182475b4fd1835608062ac820086fb0d64250837c9f9b09bc13b823d01913d5e36886cf05f2119a7a1c0b101913cf62138654906b211c41a4e279c4e3ada3d7c7af1d853cbe0d6823d00593cb617581e89e57007c2834eed8a8e0e0e1a983829dcb3d5c3718ef69d670d4c03783849d1f1eac41bc829106d39ae15a83309cd31b7c7784e63835615542834e578fa61dc271bc4b307f138d671a89890cbe261271ac6610cc626da3d3c7a7108e1dca719c7d3102938c63f18e2d908a1dc2627ccbb058a313a713cebd0dba3afa70fc5070e0a193c2484e1d8a921662424c1a51f3e06ea3b2c8490eca383e40184c6907f213437387678ece20fa700c35106cd359601d80431ac937fe42287e29bf306940db464b8e0a192a6fbc3510a1e0e9c1b3464b8c9612426f8c2c50a2200fc0dc47b186321ec442287c49bb308ec05b80f69b9f1a2c38e4dcd82ca12ec0cd40d189821cba066c0cd002603426e5c70309721b2c3964dbb8d0e19d42834dab9012202c3e84d9f892a131261cc701094a19f439047c98e0e12f42fb872e8e3f1c0438e871f0c921494283475980aa0dda3abc00f0eb21d5a3d7cea10dc23b2a3b7c523043e166a006c511036d002e005805f001a018c717453d8c6e0ac2006c00b0202017c0068e38832b1b2c3a7400d8f5e002e0808063001a3c7c006806100c601740058dab01f2065c7474087887610fc24840858986068a02dc76f0329002e0068fe5001a021404380f900c6016c0cb8da11872367c14080f707ce0f741f28023031205ec0bc82f905e6337402d825d00163c9c79086e11dc509760d5854f044607f2005c0f9001600041988fd71b763fbc12e853d1e5e3cac7318df70f923b9229ecf271e5a14f4773425d84360974155453d8a7a1bf400580011fd239942888571102e1d643d381b905860b1c1628df91be214ac325843b0d2936ee31a82230561367e031800d032e03e46cf81a298730034042808700c630e407c828107ce06ac0b58fed1fe1368605b828701ed367e26d8eb2987300340318eae9547147c2cc400d801a04040308aa31d2130d615e83309547003461c475f8d0a1bea13ec35b077215341cb40bb856a0bf2006c27d05f202ec0068c3502020214043805d02f637442ad81ab00b6002c000828107e607f4111821b18821d7c7a18e6b1c023bb479e87c98a6e38d23afcc4101f2002c0008aa30c0e1d7c72b8eeb0a2214d42b988170eb21e9c06081b68ebf310400580010ebe37fc73482c506321f1c3ac87a7018206d23afc607188214d42b9881b0ebe1f2418c8dfd058a399a620cee91e621b8479c4aa3801600046208e571dd6144429a8571102e)) (q (ReplayFast.packedGroup 6 0x3854698806b1a4d385602f806100c6385289fc523227b01240ea50b1877a42c2820c52120811e362f082c70f1944e628f9138a277151c0f3507f8d2a1a3c15a907ea15701e485540018002024289cc5490c361bcc2cc5137896a1cb21b4c43306d1403e03c900ea26b13f434a41b5858a06d20dcc52f0371193632682c0a267367418c51318a5e015c7c3512fa01a022a896c0530a5a0b5c0eb512b80a20dda894c52f00ae36c2893c247066144962d58246a24713f427686948017045c158400180160002890c3b31b4506e602b837a827704ec0dc50e784f6439a88fc521077e415a859c055216543d610f90f4a21b1484886507787d641da2f0c2c7223d177e28f86f30b2d138e2ef84e30bc144462a0803101f6444288fc519037144761cf8382a237146c70051198c6a0efc2cd5117828e0b7261ec54d0b351e3661e831882771e3409d511584f2212a889c54100c203fc888c27b011e395c0f3510f824218d4159510d876a0de2885c55b03f938c629f8063006204041c18e3101193e767008f9d0add442602082c50371441e03582e9210144161ce806d2049440e29681d6a2030ad417f50ff88ee11a287ec1471eed43ee0af8134a1f308ac024807521e943de29181d48fc710943f150c3a1861e9285bc549216d43d62a785231f0f07fc0fe81d71f0e0752879c52f03ad43c631a859aa1df14bc0ea50ed84be0752875c077077a02aa3c6c78d0f5543a602583c30155439e29d820f03cd43962ad80e703f942ae14690638aaa3efa807c28d201d1fc685590bc807b00f43f847f3898e11d440147f1881a1fcc3f88fa91bfe418a871c2b505b143862ac81fca1bf0af479e50dd8486141a06dc293064a0904016813501b3120424383fc800f036c00380d8a1b7110c6d850258a72143c81250d989ea172286bc5ab0166091a86acf9d0ad5434e3788e54a1a314742cc50cf8a3e152c3778598a19b128c38c41eb8f6e07aa865c50b0c1e15aa82dc06b20b541f6327907ca193128422350c78c921bb483e50c5902a430e6ff8eeca183050409a50bf8a1a1b8c2b850bd807a37da1b4c51706d142ee25f819a8eb71d6c06b508d85d2423205ac0b5019142e615b8134a16f186c2cb50b5844a01d405550198a961bbc8344e4d857604d23bed0191c991d6e3be875a8aeb088403a90108ae70de41bb852b0891137e2ba84df0ae542ce2218f7890ab1b8442a50b180ee4012857c52106f142b6260819aa0c7418c70050ab9f3a429a854c3d507f9429e287856ea11b3bb4843d02b206941c637f86490df9417e2938378a073120424383f8a05b0f5401650199ca2083472350118506403e2aa81fc9f8711dc7e150078ab60e5a802c54d072d3f0e23d83f89ed712642634f579f1a421a734c5591ead373e1db902c8bc7019c2f148558a76401a425c0612009211e1d2900e86cf0d441b348458a764232420c06120e120ee0d58fc290731c1c7b547938a921e4a355c2eb0d5520ce030884690530d6480c480b86a64042404c06f20bd1ffe36e8e68801b069400647fd8e02373a29ec1290a7906ee0d281ba836b06940da41b9834a06e21b2c35106c90dae1a8836a83d7069c0f541e3834e078a1c2c3530709079e0d381e683cb069c0f2438786a60e1a3eac6ed20711e863ea87a08f131f543c447cb901620223b0c7cb0ec11e063e587808ef31f2c3bc47e98ffe1fa23cac7ff0f291dfe3ff877e8fdf20cc3f747bb90661eea3c2c8330f091fb642087ec88eb212c23a47c390aa1f0a3fac82910751d7641c87f48ea721143a944758ffa11d2007c75d001d1d6e3ad800e8ea71d4c00747618ec2003a824c069209140d60379034a0170d6c8054fed83523fb279ec7051e7906de28a81b69fef1c0c7fb4eed80de3bb26b2c03f1ac937360c28dcc9be3084c6f8475986b21d627e7c3591f9d371e1ac8dc69fbf0d647ef476f8a9e1dba6d0c0791b4104d60c381348cab1c1432a4247835a091a394c7030e511cb6381872c8e5f1c0c39741fd835607f20fdc1ab03f507660d481d883af06a40eb41d38352074a0eac1a903a907e60d581f886ef0d641bb45ad8e0e16b238ec7010e391c6e380871a8e331c0438c439786b60e5a160c1af058110be1af842e83a306a40e8419b830a066a390c7010e410de61ac837886eb0d641ba4fc180fa3f02825c4bd209541ce2ab907284bb01e412e40d18e0603427d8c0811f61368e1ac8da2a14b0c9417e50a3805a13e40fe50a1884a119284fc15b0059422e3a7867d0e9907a629d81a7211607a213bc0750356088414081fc84e309c418f8276a13b11ec1fe502d80960d6c816509b8bea18f284cc6090ad5425e2d285c8a12b012c1e350938a4e415a848c2b11f0a0aca3dcc7cb0f71416e106905a86cf00f41b3508f81ee0aac7eb82b1016e18b413a507d8aa241f280ec5a51ed120f6106901c8f2f20f43cb508d841a1b84049908b9c6615c27e0c1ab05f23f02844c8030fef212c3fb50878c961244099842e9fd304bc248444188823fa2842c1a704f6079a1b4c35106d1420e1f48490a103069c0f4505b834e14ec82d507f866a0cc283ec7250d9d080603e81ab05f2080281cc525207141ee29c8382a0f303b401650238a72408a716c5a709211dee716877aa097180c398481388c2412a274c7b909d21f2c409507787e2) (ReplayFast.packedGroup 6 0x4ad63618506a5673dec09b865708954ac61b68530a55f0a940de926305b14ab611f85aca527164c94950ed809e43b2955c14708954aa60e28238958f2b1c953c49f238d4a9615a816305fd4a8e87781d500920f42950cf89093e213c8e3529f864a09d294ec2cf04e94a6e32d8810a53304dc7c1529784e209d411d82b084a306c412846bd8d661af428352958bce17b42835293854a02a4948c1bd04714a3e25b83fca51b0e2423545e98bd217bc283403d873600f2939c4b324e544c610e9130a44b14ec91251f580c247d23f8c3a70fe144460339110a04b0e748124f8b89563e2a84cc53521314476031911ca37b10b48de51578666455a0dac03f036938c61d18e30a233148488c50e581024392873c06121cd499e14c928ca49b0cd49334729897a1ca290fc0772499446e021911a996f154465b517f8446487a89dc06f2275126e24d917ea0831534820436980820da2405c06d10153b9677286dd0dc23bd2941c4bf2505493e294924ea1b714ac86d522d86b648b2877c05721dd44fe115913e87ff0f0c1ff50078102401a7f6c0571fd94a362ff81f11f354a2e26d8420a26b127c3c38f73031e44d47bd5289866a051c34582dca50f07b417d5285893a471a941c0f503354a0625684c6a4ff1a14224527d897a03943989193215949ee8db92798ea23eca7b5c4ab1ed530a62f9873901a1309e6148c27092149de0bb90baa4eb0c2c1a7517989821cc40b19179215949ce20a927187fa11ec26e526f89821cb2936c477090249ae342916aa4d3058c17d52678cfe1c6a932c5f101a1498e192831d037a09ba8a7c291052602c48a751498666452416d5261866606f48a49156a4bf127c0c847298bfa1ad4394525d882a137292dc0791fa1496624c84c8a4af17dc28352558be61caa822c6b52089494e03a82210155494602482272469493e027826b03b140560869014a49b0eec91850db80aa436a84cc50b2131492e2ac81fea4930ef41ff513180ea1564898503b8a4a40ea923c2e903d1491633e871c99b7336c664839b19d13e7e28d8f9ea48705fc234524180e20fe27cfc0431f3d48fe021851b1bf13cae0108f2a9f3f38047cf8df8a213146c884523d8a1e380265bc5a50e4a18643024c839f6a1c3263bc04f2479304627a85cc9807015c91a4bfd98ee30445fe820d180531de6418cb7041e31da641c2170416320a90fc6290a9e487a91ec52904d607523c9c793080148ee1e380aaa473048c1595215830e062490a5237830e062427f8501005948d6130915082771464165813aa467148c31a82290b3548c608e8045015548be1168c9aa45b061c0c481ab010200b2915c0d307f1489e9138964a453150430683a704121fc2913c0c114554896285820f0add488e24f870ca21702048855221830a068a7f7c1851fdd487e28e859aa43b1adc232521b8a8e0e1a90cc5472001485e6648cf7073a336a90ac4f1242713cc01652118a4e012c1e08378a41f0d6c1fb520d82d61afc17f520b8e661c72904c9290a0d481e3378654a40b41cc0c1520382d6060a900ccdb073e33228ecc05323b147fe27e85d0800300c400051fd8b4a398a8fdc35906b60f328fcc5a50e5d47de1088090a3eb082c04851f389ea17428f8c2eb147947be4248e00a25f44bc3d6482b8fd220aa836d06d03cd47b61ad8400a3d70edc1da82328ffb129419a87fca3d3156c0409130a3cf051c0c151e586be0d6c23351e38a4e149422251e189761afc0bb8468a3bf1c1c2d48490a3bb06b40d5828ea3b705bc0ba802ca3b30b5c8e151d784820a4a8eac5c10b76141a8e9c6770d12141a8e8c499238d3e8e24c91c71f46131a8e7c499238e3e8c26451cd88e204143c4c7891019472e2bc838f078d4726243848308d1471e0608190a31b028c154918ca2bf07bc8af51c589fa1a5a8e1c52d03b147063018294a37f1adc25c872ca37b12dc0af8468a377039c2fa82a3052546e639c86b71fed46de35b904aa36b07b418051b38e7a17cc397519b8d96466a8d8d1b1165a0c3458951b186260c145ab51af83da429414851ad8abe1b928d5c4b50e761cba8d4c55903f5469e24b8f90a34b10b409a51a388f211a28d0c07903f1467e7d383faa33b41cc80382fca33705ac17f5199827a050c016519787aa3f528a8c52903a944d609b9150a0533eac29291350b9913de27b9028a32b1ae43965193a0e60fea8c7c419231d464639c85f30d25463e2fa80e707f946362c88238a31719fc38e5189829a11628c3c1f505f5461636186c92307170c2de8506a303169429285c8a2ff1994385517d837a0adc16c516589460cdc25a87371f561cb439785bf22c945d60629174a2f708ec14d80e70c060a4a8bcd00f060145de0de82d8a2eb030c016517381c205e28b8c1bd045d45be15a82dca2db128c38e516b828e11228b4c52b06f1459e2aa81faa2cb154438f5163885204d28b0c2071cf5457e070828ea2bb1e843fc48438eda210a30ac5650c29456e0de915722b31c441375157837a0b6a8aac42508cd454e1c88506a2a3195c16e514f80f200b28a6c39302d211aa8a5c5c51f552fb634f86a517d94526192826ea28f109422251458cbe3dea0e9c52d03a5450e11f85c8a283112470ac44500aa417a698c5250d2213f42e44d2783da0a3a692ce151a4e01bc0368d249a4f))) (q (q (ReplayFast.packedGroup 6 0x3da9c1c42f09213db692f8f6d0205495e25e872924ae1cba9c0c4ef0b310b3e1678330a6ff4c4415b8330a6fb05fc17f537b847e4bca9bcc4bf2622066c1fe81612059062e0c58b86a6ef01d4870537580ea07fa9b9cd7b1a7603ec6da5371873215c29b7c23904624db603a8fd0a0c701d4831536b8d7249ba9b4c29d26cf08ec7dd535d8d7e4d160bb82fea6530c9416c531b896e1b2c90452eda2ce4bb2987d03908cd4bbe8d48fb103f201f423552ed9f6246841fd52e99a5a08246ac52e78e724d6a971cf831ef604dc973529f89824c2a933d32d24c70c9417052358d961cc2904c5f10e613eee2fa8fbaa3f305ec9414db79b0603ec6db418b8682062a8c4c48f0b59456e3429316a13f1a147dbc14705bd3ebe199929f05b13e3e04181829b8306f415282709b73419c37f4bf18e663eca126c58f079d062e5eb8bf1066a062c33f824d26ce03e4399924d0e3a11dc23f8db91b823e3c09e81430346034497585a51f2e4c4427885cc9f1f0b7c29491f90b99370607c8bf103161ccc9744db997e2062c33f83350e661c7423f924d049a4d9c07c85c70b7e068c068926f0aa21abc7cb920899231a0c0e282de97e309345ea47638ec620b25e3c72123a62afe12192f294fb4b8c233428787a617dc2d641b187120f220c5c24d26ce3ebc0c5932903622f5c15a833501f2068c0c2816324d20cc414390ac94db1a6c8c447bd8e263e348e9471f9f1a1c7a0d8d27917e1062e7d78adf03624d747d9936b031509460e182de83170d3c3e687870ea2062c12847bb8bfe0a442ac92b884a31e1c98787bd066a4c6c55b868b018209420c5c137028e063c0c5849d01822afa10cc4c125de42b47c6909e836309349b38faf15be4d143a8874f04760ccc07c8219036229f49338f8f22b6498c0d782b90b7e1c442e385072666009c06441b18e9e4cfc3a8833301f232440d18f851f2e0ae45e887bb0362499c93185bf0b8e48223ddc4c106663e5c99f868b028e129499982df1f1a4bf40e592ed1f6d086699f8751066603e414c8a7d24423e147cb8bd103621a2c0a384a526660b7c91a872083632f4c1a787cd0f0e1f3c3dd823b01f229b44948bc70aca12740c8818f017a04dc10c81b1034508661999368836306c40e482d12252086497e80fb1b8210cc6dc530f894a4c6a128c72105be16bc128530ba61e4c2c95c536b97a60c345af536984ea1c4416f53678e061c045f8535b8be24d229a3c1ed24d14d167d98bd6a64b050c16c531b978e4a1455b4faf81f23ebc0d1926517ad3ebe1268faf17ad4b4e1708b759b46112a5b8c051088d2d9634d86f8958f05e40c1424d849a4ca407c932095534d7c0d147998b2a1bfa126d35b049a2adc19d92a116e109361a0932901f21e6412682b503da49a40d1424d849a4d7253fc5910c751efe8eb802c8f3b051c15b9342849b4ca407c935b034630a49928a7f0f3a1e843df8853228a0cec5b28aa9028e3dec0608657049a06c416f4a7f86764d123ccd35b26521e6453f833f263e287253fc5f3268e4c6c5e94799a5a629fc5ba8ac70f3249d2969c0f9034630a453e92d2a6cb05fc85681a2a6c706bc97853618be603429adc34126b54d7e0b29282a6b74ca49ad80f926424d7619d8b74a6b703e40d1932925eb180c97a4f7f9ee61e1c199849f226a3e0c92f8f7b0e1a0c9409b80bd0cae3dfa9acc33d06822c129abc707047e0cc29aac33303961a0c16d476b8ed6041a9a9c161213d4d4603880aaa6071ae49814f7f8b5e3dfa9a7c18105bd4d3634185830dfd4d2e0e5868305bd4d2625e872ea68f1ce43495345a54e2aa29a1c15b22c54c460789310a683373c22350799ee61c32079c0f320f14cfe0c382b71f094cf616c933b8cae04dc99cc49f2646063a99bc3f307ce0f1a99ac2b90c92455a97ec0ef25f94cce0e4933182860b7a986d26902c64c340fe5323909e3dea956c7bf0f392dce24192ac94fb2dcc9918a7c96e70c5c1858b72a633460c98c8506a65f110416e532d84ea18b4136532b909e4512994c33d15e94c9e34782dca64b0cec5b95323861a293a990c1a3263f058c941531d8f9a0d3a98dd2d3062e29b298cc5850c794c5e16f90ef0895278e19e833f13c54c560b281a2a6271694137531181d600b2987c20110764c3603c90aca61742ac41d807d03354c262ca86faa60f0c9489a530583ba0c2c73a5303897a1cb27bfcf7f05bd4c06192831f0656437297fc325063e0b6a97ec0e900594bee09e802ca3db0d748f652f98572195297bc2db05ba014c0ea52f5a57208ec07a92831f7a3f0414b52f387a616b2978c2b700594bbe260816103354bb62fc85ff0e0606142608f8d25d94bae26092eaa5db0ccc7c28f970572141a975c17b03354ba62f880d103454b9e32b82e0a56b1b2495a476b8ed61f42972c64f0da94b8e24383f6a5c303d40d152df85224b5c14952dd8aae1b5296dc241052d4b6602883d0a1bb3e5c86e833095bf0cf456f52d780f207fa96ac799069d4b4e1a787cd0f0e4a9c55b51858be212f48c2873095bf0cec56f52d185720cc2967c36d0d1a14c2966c4ef09d61b52965c2b905c14b2694f82e0a58f208c3d452c586623e5c11f8506a41f0d7490752c3902a37fc82452c180a236c295fc64f0a0d4af603a81f8a57702dc12352b989821cc295bc5ff0a0d) (ReplayFast.packedGroup 6 0xfda73bc325105934e675f8d391cee3adc74f86e1108152de19f8349068a2b5aa5aceb51a760ea475554b3a2520f42a58ceb51a763aac1d48a02a95f3b146bd824b1c9d52b66e383d0a9573b0c69d83a51d5d52a604f94a893ef0c5c18589f6a95352841f583cea94f3a147798d8b1dd23bc476f85410fe127764e0830b13b927fe4e289ff061e27baa52ce7905d23882a51c54120012bbe2038aeea94310449c792dd07ed527e406949d8eda0d3aa4dc497092a2f32a4ac487080120b616e864910594c9e0cb9311056e458a416d3cd264d1e063e5847089c752547798dbf09c6001c3c0882ca933101c5d7476b8ed60d3aa4bc40107fa104483944578956115aa4acdbf1a8603ec6c554118a0613e436a401d803a00440a546718ce25042a49c3fd0922109c9ef47c9894a12f43e487191b7617f43975437894a50da50ec341067e2872a48c39108dd471629291c50b91059e0b381f50601523e28e85250ded52362968690a9170de4225548983da42946934e2585d238926cac0fb1b29521e21083faa90b0f9c76042f78c1e3b02098c2f702614afe7c692bf0921520e2e3867b0e3537ae16382c51bd504c609882c0a903070c04e822e85831944160547f894a1112a3ec5250d2d44960ae9124a8f71a1488b464d872211aa274c1310c9907960d384e903c951e6358842b08c951de35886bb230551d621681350652124270fc5571c3d51ce2448134a81712dca05928ea8e30f34210546f866e19bc38e5431866e0cc25a3cb471f6650c2099c133092151b63cd8782a8d7164411b54698a52172283fc52b20fd0b361669414a8cf16fc2e392b4a8cb1adc80d54638d721cc2a30c7f50d4d50c6a188af4a8bf12f428392b50bfa1cc25ebc6cb20352d1e5a38bd68ca7194c21682c0968f2d1c7ed545d857a0bf284ec4772139516e14c81ed1f35516669f8d8302023b025cfcdaf0ad92d1e5cf931f068e2d1aa2bc705057e0cc20acc023002a03220aac0a9079100260ac800902a951561c483cea8a7190c1f3863aa8a31c04252842520ee119a427d415109e126aa27c163217551360d481ab0461512e1f390baa8931afc37e5245894a4912166c1390599511e02280c8a88b13ac302544385760bfaa20c0a9030550be118942f046d50fe0b190aca87b1924368543b8a9a141aa1cc67d0dfd50de33e8718a86b1cd49325433808a01340c15431867a2e1a9acc595046d449615d9286973f4d645cf834b15d90a2e1459124a85f01248e151798d7245e2a13c529284d50b6179828ea8570af4a14c6711e79509e02481d6a84b1afc0b5844f221611aaa11c52304e150860b584b72035507e290844aa83b1a0433892b6a83712fc80d54199f06396c1658f7aa82f1a0437f5415893a04e40c754138036004406450f380ae43ca3cdc7871ee63e0c1648f7a859b1e6c16654118d02141a387c49f0e1e497aa07c27304de013c881540d804a005c0644dbd86be0d64222466d809e013416c46698e6a4d82270c66d09c219a26a0cd891a8203ec6de52b78bf24adaa05c40107121082a04c05505b1501e6e88d9301f63542a02c3350032474ca01c2dd00a60b6aa00d01905b94ffe0138019018d4c960e19324a7fb0cd434584a50e414fee0229252a7f30e6488d4e479c8e0a5a96dc4f90aa24b6c01653f7841a34d29fac5230a3e0b7a9f9d13f05bd4fc61c4930f896e4c3a9f7c0f50bea0a528cfd19f052913d627e84f50da94fb60e782dea7d709048cb53e9835a06ac14853d781e64f5a9f3c3d30fc54f9616c93cd03a94f8e29485caa7c307c414a46ad8e0e1ab29efc5fb0c02141a9eec17302da00b29edc0f525064f660ff807d051d4f5e14a91d703ea00b2968c70525a14f56026804f05bd07fe149828f0aaa07fa905c3350cfe482a892c0b7224934762608731215a118c1fd4d159a2a347407d80ff1af14f4e2168490a7a306a40d782daa2a70ff41fd83d322a54f3e492892900592d1e1a08b46a79b0b6429682dc833306647ab53cb80da0e1a956c2db0a524bda127d2ad049d09460a18250a793050416e53c78d720bfa9e2c58f0dfd4d1615a9344a7871a0c3399294a6471564368519b856a466a953d323254d4f062c88642a77f084c73d470f8f421c3a893d2bb066102e624680b907a6449a126c41104994ef6292851f0c714ece244847d088d347e0808d1ea72715249c9516184760a641374fd78bee4eca728cfd700223d0a723cfa7080134a66948e5122c234f2694cd29041e08547234819904620628c3c167230d4eee19282d104dd34a669482091a5d4ee664d8330a76f155430253b5897a1cbc39685f725694ece2fe91d2a7630ccc34485c70e354e062a593810da14ebe0ee8e78a49711ac03a924aa75b0e2c1fd53ab88561ac433992f8a753460c9d3d2f30a0d38960bf8e24a74b180c14b53a381ea0a5a9d0c3f308d54e7e15a82fa8e1f214c3874db79b6e34fa6d9c17f045d357e98890ba8e4f1b5439391549a3b34746af81011b654e7623b847b08014e6e318861b07f54e666008c93042e328268acd1d1a2a03f469c53978af6141a9cace1d0b324e4e2a587309bb337647eb8272a72307741878e74a71f0e249c6c4b707ed4ba69748d34a71712dc53e52c98a3a147c96453898ab201e40fe53878a961b42995d32b1f054e1603880ab0026)) (q (ReplayFast.packedGroup 6 0x4c6205cc5871f5a15ec25e85f1241e0ad499a86c322ae0fdc7b494cb091e02e495a82d329c706ac11754e182da106432782a9014e5302a6fcf1f1e620e946a854db897a4384398464f82da045c32752e5835214a497885d08ec71c0c99a8762a0b341641fb52c18a0a013c067802d0666095ca2b4763a0ee155ca6492e48c9f05b420c85f10ec618f43278fcf01be038c25e920f021a044496084f30a52149410c802d027a0b7a960c5f102da106425e873501ca039c3b1864f25823da431e8c9b241e1744199918529b54bc6199825903924bc2a6dc73929af52dc4e78ea0a9870ccc38187311f2e3eb48c192d104b24bfa8c2c7031f2e4612960c4c30be2129c25e870326321cc24e3c20f138d193e0b687630986193a4ffc5272581193e20c80e70e6a129c08883cf0be2326c25e870307d6442c1c490770c9e1cc227ec5d109fa10ba3b1c16d0be2106439c876313fd52ae02392faa2274f548a480ce93ff3f7c06f80e3097a483c086811113ee13cc2918219005a04f49fa49f7a72616723bbc54d200a41dc2ce842d09e6148c10c802c8ec705b42f884190af216143b18776939f27fc4fb89cf061a270a3bbc0e701c6039408884bd07ee121c7b481fd241e0f246d880170a0e1ddc88986c11ff5444e1e48db1002a05e4a6147778d8651723b1c3bd0e7240fc0b680e701c615e40fe83990c4a17c4046c0f90e46181c046464f8e7217c425e864f294210bc0ae939e8433050c02c408d9d8e3b1473c8eab1a76168c2a0803700c21ddc046416d8e721cd40b686370c621d8c208821901093fbea6b8fa68433130c25385f1097a1c0c0c292b925d642b4839816502c6100496683d51f5a0b7c0d4821904a2130c97585f1257212f4856816502c64b347d682df094e41cc20083d502fe3f040c28703035208640279373295634bc4b1476382da0f8c2618735094e18c43158637082217c425e87030e46181c0d181971fde3e343b1944d299a060c04e837707051d8e26181a301d6065c3b19047a88e20ae82381828ec7130c0d184bd0e061c8c161882b0bb735ec7638ec51c9e3b0c01d85350b46145412585db0ec606ea415c4c3094e3e340d494cd29a6533a1c1cec71d5638847628ec31d5e14d42d1806d073a0e0c41585da82db1ce42f884c302da0fec889863329b5537603b80490155536e0d192b925d642b46e6855702fe058c83986d507a21924a6cd12905bd444e2f8816d09861cd425387392226068aa6bd31b200d444e25e83fd07aa123c1fd870325724bac856855702fe058c23186d50a0a0ae43248219105a0b7c02b8251063e4f6c8858d3b1d4239e4105911282db130c0b681a2a9ab0ba43c654d380924d42a68c7031cd54c2e9668faca17312ac2634a7d80d6491a0b6ca7d0c6618b425e85f1241e1cd439c92b901ea05b41fb848729a20a94a6994d5261608d404e818101d60b7c324868f09e64c449a990b8a9ab17c425e92b9241e0ad4364816324d206ac13b94cd0305534e24380f5030a12f490781a903864c4415b80b905a6065c09a54d18e0612f42f8920f01ea0aac9bf818506663e5c07594cd1f5e511ca67c197030553360a194cc9c93101c4b24d2ba99e34ac10482151a6534ae695820f1c91533e7368d55040e3a529bfc18506663e5c12981c926fd533609e9310a98f14ac347416d8be24ae453e87350e7212f4381855707d603c40c284c3094e41dca64864f072e5284217812f02da4e7c13b8182a95326649f9c33d12e54cd62f884bd26360e5c364873085c30c9418f82e09cf7072c28f9148911b223419e88929a5f4cd473a8e7b042e34ba99ad3351a7a083469b5335841e082c7514a7d94fa021298cc07b0aae326ca648396a61b04f40a180f294fb130c39a84a7097a17c49078703030a4ae453e83331f2e4c3436386c12992460c7b4863d0a0e148c28f92639f9a09c4137804d24c54c36381818514fa0ccc7cb9319097a4c3407880eb0be24ae42618735094e483c39c84f5259a531c1fb84870e0606141998f9725721ce40cb93350c7a1f54999802d056e4fca99ad2cd27261b5499a859c94fb4c6425e930d01ea17c495c80f101d606142618735094e483c39c870329520594a648a7ca997141c34781a905bd532622d9076a9534c2c95c84f5259a174431e93930b3a1b5428282b90c9e5204016935327e704f409a53198be24ae40c2930d097a483c38184c327e60ccc7cb94a907121b1c3608f69263152a6381818506663e5c2f892b90e6a129c25e920f0e7213d496694c706661cd439c85f125724b3425e819729921b549c994a91b620f1aa64c2b92986060441654c787d6387a9f9c5f1097a4fcc1c4938f090e53160b28466a7e74c342f892b9030a130c39a84a70e721c0c27a92cd0ba218f42bc86d50c9e41dc39c92b909ea1cd496685d10c7a15e436a8649032e530c0c093f2a9870f240c181431b6138c67578ec71d6a35ec7188d3aa61b021407a85f1097a1cc436482b52636483c0cb930d273e06aca6190071ed24ad42c381c50c7a08e43ea934ea98703d42f884bd0e621b2415a930d015253062c994b3a96608e2a5fc4970e1552f621287e307b2119a96ec73125a24b72a5dc407176152e67cb92f1a5e20cc2889cdb5296a37947638d3b1cf23ad401991129cef412c73b82929f033e041a74ebf88f6) (ReplayFast.packedGroup 6 0x130c0d1819703024ae43ce809d273e0b7c988868d0cf213ec1bc86d508a2217ca538f311e6a37f47488e390a6a400242fd2e51eda217a962c08d07060aa405c9267898620ec0d15227835206ac11a45db811a0e0c15485da9edb47cc7b68934a3e7030445751eba07e070c12882390d1a19e49cb43838706037c07180e702221cd405c808d23d6106425e85f1241e051c8f983f71ed2121c23d92c50892111c11c868d0cf215ec86051f3a07e051c3b19481046e00b4802842921f547ae25e85f10832483c053859307a20f3c31e836f1cee140401691e7046e05747d84e77993606f473b8fb123d540fe0d494e2870740fc1f186310c56023405c85f10c0e0e0a02dc4af00b50e0e26181a3032e1e748f3944d013a4c441ac8723070540fe2f8808d01721ce481f511383860162860c379002e141a81fc4bd241e080c26181a3032e4ae40a391e7013a4c9c0d78505035613ec93486d508a206ac7638e791c423794a518ea08bb702e426181a3032e02a48f3408d81721ce42ed808d207e18b431985f1083212f415182a721820ff423d848707f60f4c9078147088e1124346867906f2005c28385570e61430625e83fd08f6121c1e983fb22164eb41c492fb259e12f49078123028e0f4422486790a0e06bc69594a105fa2234414503f8be212f42ed8419011a0ff423d848707f602e439c903f218218f40a39341088e424c09550c18a9a489c2ce503f8e721cd405c85db011a17c425e841907fa123c1fd848708f60e2481f863d07a6478c2e8920f1cee0ccc052812b04b64b7281fd03f222521be437833f11252716406876d069e27ea4e0c2b7218105064e2833d138102362ed81170e6a17c42ed8419097a47cc1fb80b9011a121c23d8f69028218f48f185d1258a0ccc086932d028e4ca28f9c5db022e176c20c85f1011a0504071933501ce4c64072811102d9140627985010ba143ee15b90fa93ef13ac8f94141811a17c42ed841901be038c25e920f01721ce40a083f7244e27da0a0c54d207e1674279868d089605240a0408d8bb610640469267014a0f3a933c5db022217c42ed8419011a18cc0868e30811b176c08883eb0bb6037c07184bd0be2106490780b90e0602341e8836d06de530c3168c9b088252ac086926703aa0b7a933c33324ce18b464d870303524bc2a61c5f10832045c31e54ab887e52a621d9076811b176c31287390c6640fc1cc85f101ce4c6404654a1897a1b5439845db8986176c0d153c99f820a52962cda325894d069a08448a66319e479e531980f2536a97dd0ef258b111c16b844482830504016522987a20db42e8522788f6121c346852108891c9e009801101ed176e05c87390be212f4391860705864ae439384110c6e18ac318922925d642b48398dcd02c61004966848708f6111c6d190570bb5473691391cca45317c4393863701e218c4315841101721c8c30382c31076534c91885da8e4f17c495c80b90e7212f439383fd07f64bac856848708f646162ab846302c6112433c86d48e4f02e439392c529a64d440a4804b008a17c439c918501e203d4a6d92fb066648a297dc5f105b20c949969229855648a2972c407295148a67618d7b1c9e39e475a8ec724523aaa962c83b017149f623d8487088d461625e93930b3a1a3429092aa8e4f1c9c05c5113828e111a7f7c2df05ba0ccc0ea4e7786664612694c6792791271e19992c48e4f17c407880f529b612f490792b90e72065c0a3883b013e4c9c9cf850509f652841f587269077051ca67438d826e4caa0b6d4b71d8639e475a8d3b075a271a05cc16d0e6a1ce405c838d1a520aa42f884bd08320ff41ea83fb241e028c095864f0356020441d876323760c7c73b4d2982da34a409185f1097a05b420c80b907fa0f4c1ea8d2905460a9c1238633071a0fec7f7848f24fa444c6958a57067e2722960ca57061e2d02889c4bd0e06444c0c190730e61444e16982ce9a873bc46a18e85041e529a694c5f102da10641c684bd01720ff41ea83d3091e0fec90787350e7234a403b92c10c7a444c9728730a227174427985290a4a444a960c0770a9a167427985230a3e444ea5582de9a5302e41c685f102da10641fd8fef097a0ff41ea83d3091e483c39a87390256444c31e8c7725824b9469487af14e14b962e187350e72155ca6152c18be218f42e880cf0a4a4f52889c6250a9a1674291851f22250e362f8816d083202e41c682a9014e164c960812a871b17c425e838d0e614b0631e89ff07a10e360b685f1083202e41fd93ad097a0ff41ea83d30e724b0431982a30719484e1a28b4a871b0e34a6d80a5071212f490783d12252484c36a92cd0c924cc46d85213a73e4bec0ae92131b614b060b680a5083202e439a8739025617c41fd8389071a4eb425e83fd07aa0f4c247920f25ca1b542828649258220ec16f52e5a5ca05ec41d81ab273d4bee00b837125694b9615a86c3105a532c199858525b2033a41dc04d25f51d8e99a8fb08c9f52048b880ce817317c425e873129c205b432782a901be038c2618735094e12f42f88419241e1ce438180b90c4a326c3b18f6925ca044411c40b9822210642f882a90c7a161c2bd80e301ce130c25384bd241e02e441d93191ed253943608507035208baa72c4bd07ee123c07380e31076037c90786d5045e4b0471853198e06)))) (q (q (q (ReplayFast.packedGroup 6 0x2342618857207e229c30d85f50bda179c11b92a9097e06143a586d70f7a216423c8fc306b6398c85d820125f1229e42b903f097e061403d808d09860ff41fd863d08f612341e9854d0e96216619a88a890af215c2f385ed0bea186c25f807b011a21647e180cd22163454993485989861d2c19a86d7030a3e3439086890cee1ef473181ad1a5e225c4534857897e01ec1fe83fb0c7a11ec24683d30a9a12fc0c2807b011a130c3a5833510b239dc39090f70f7a52849b9885691531ef439048a3852a3b1c69d8eab1d8636d473c83ab04f6083c5194895a93e11c242cc63107fa0fec1e983d50a9a39dc065407b914601ec310861b10b24a448078d2f0c320ccc933808d0986068c07580f1112a4f0ca6693332651225644a83411151389e89491489147130c046807b0c3217b42f383f510b20ccc31092670dae1d2c30d9291201e34bc1f9861f034606140cb87bd273e0f3c9c18e492956504471388a2a4cf06a4a5352638666498a42cd26710b14ca69b182dc9a731acc37d48a791220d1c45348598986068c69c873f00f60fd431083f30bea187c30d808d079e216499493409a73130c0d184c3011a1d2c19a86d700f60a2c31083f30c3e186c0c2889725a242ac418823705860f3c69c4b7596ea45228e6c07923994bc6242848d07ed20ee11b8079272d01ee26181a3107601ea970c1a9035a4cb2962c88b0e95013606481c90099270621489c0a4530ae49984fcda58a26ca6e0c3ab1e11225e0c28e6a911717149fe476389323dba03dc4c300f6068a1f2cf8d2732222a03dc19701e203d425f818507ca0ccc03d84c31b8218cc31b82a5241e4b748e68fcd1a5639249148763198e302c67683ab112d3f3625f920f01e203ac0d481c925c24dfa6e0cdc10e7e0f9419984c325e218ac253947304e23f3480a9184a8e703ac25f8185066606a40e480c904e60cb47c69228a5e3065c25f8dc107ca0ccc90794b30c7a4bc491481ad281a09b2978c4bf241e03c407581850352072497892e1a6224b849b19472a9671bcc3129149035248a26e0c4c30346130c1f28dc1030a12fc31b920f0dae0ccc3b14dc1898637040d1518586660724999918505b152ae1af850309f21b442374dc189861b5c1f28333030a3e5c0cb80f1097e02343a585c5299e1d8c0a1901525c2140c27884f923ca3f346e086311f0e1b3c69787af114547fe8ff8f0d073e3c82a53c1ad04dd528e1ce8d4ca3ff0e941d58f0495632cfc1a38b8087cb0f943198637010a12fc07a920f0556489c91443e595621cfc03d91ff08060f9431883e310b20212a50cea11a76084472748598db621629ddc341152d216626184a7030a4b74a4d94cf10b2080c81f94cd1f1a222e64b8c011942528464a4859832e03c407a80d3239a34bc44694cd10b23dbc44551ff956247fc39f93bb010934e669c8d2f1c914eee28092e1299d47fe03d8ab10c7a1bcc9dd91fea943018c81253bba7aa3f4a9cbc2370c7a27dc7df53198aee160c379862525ee06bc19293a695634bac19a87010986068c25f8ab10c6e483c9c14ab1a5d6130c55881a301e203d40c283350e024c643188237270613e427f8fbf257639aa9c1c1a3030a1d8a87dc42d21f51dd63ba8152a68326cc1a08998a653101c577833d16f547fe96e91fe956301ec98c86310c6e100c2618499034603d407884c30346065c0698ab1239a4c9e6978964a39b46848709100956311c44038785239a041c0448f6f15614c6697583350e02130c0d18185097e483c3b152eb811a130c3a552e582d64e7a970c4bf241e5332724ce4914c54b766d183750eb214ac16f52cf9f9e18f2962c3471321407e292901f0ba149f628f852305b547fe75a94b51a7635ec08089a49d7f14841bd407b80f6164c2088ebf079d2e6e24b8495172d1a7e34f86a517353afe03d8ebf0542164c1ad84c323fe3ec411a81a9034648a6a6694cea3ff068c15a94cf24d206aca6651eb9f421c2a77bce291dee0bbc7424ebf80f6164c20894b280f701ec1268ebea30b0ccc9dd4ebf882201ec1e78ebf082201ec2c28db107913db615b8178809b09bc02693289d7f01ec20883cf0986023403d84110f7e18942bc8f6d157e3afa7b6c7bf0e4e12fc7b48ebf8e9639de00b801910bf0cd48e987208f7f11dc75f407b8f7e217c14e910b0c6601ec1ad841109860f440d180eb299e04f4a668da71a56223242fc7bf09864b8415547bf87e20fac20884c30f7e163c1e8863d0a4e326c05c8db08f7f130c046874b066a1b5c1ad8c9b0ec7068ca678f97299902e61c484110171176e23c92f889fb13bc8ff40b9802a163c39f83d10a4e129c05c8323066613f424840b98e7e02e21c1c5c11b6102e600a805500ae129c16c832905724e0a046c0b9011a0e0c2ed80a30be212f420c83fd07aa0f4c1fd82a923da04ac3df91eb0c9e40fc3b147bf8be212f420c83fd07a60fec15491ed0e6a164c31e83d1245245ec73b45db8bb60e0c26193648bb712f42f88383011a02e42ed84110c6e18c40a3903f046e08e40e18da30ec649f42004763828e12f42f891ed0102401c3b1842521f61efa2edc4bd0be20e0c05c873909860ff41fd848708f6068c95c92eb230a42b21c1c08d07060a8415282a90c6e18cc05c87350e7217c430385db258a089c1108083019a12f490780d30406) (ReplayFast.packedGroup 6 0x4f442e085c50b761b5c97b82b90e2a12dc977920f0a0e0e441e7816c8e2b0cd402684190c7a170438885c525ee0ae415b8c9b0e2a10bc45183cf23f641dc12348a3a5ba228c8d0816c91470fec7d888a2978f0cd420c80e7052a0fec84e812b233e06ac2ad835b178e189438885c5048e094480380cf00462dca85dc04d098602343a58419028e1a2c252844b089210a406c80e301be369c16f502d895a12bc2558a1a9f9b0f4c05985ac9cef12141fc4e278a5636c270ac78724be02f4199930704e5350e1a68a3a96e70d6c947839320592a1e19986310c4a4e6c84e80d91762499c1ad854d150e1d2c5b9885f06564622543c5830de21bcc5434bb1890a12341fe4b738c62186c84e854d0c4a0d6c5d88b7310bd34ce25b846696eb0ccc93393c300f52ac6240949494bf01fc1cb4a378ab6141a3dec1af0f7928ce2c886f10de64be498c4963a51e0e5a454c3d5251d1ef619282b9274d138e7e08464809b01340424247a75a138a0b9c2450b5901ee199926722920b740e588a8809b013430d862100f617d42f68247252205cc69787bd1466187c4b14a338c420ccc30c92670c3e186c25f8185049a0f448fd83e9278645240e592950e0a0ae416e84412252498a3dec04d0c36188403d85f50bda091c94881731a5e28cc199861924ce12fc0c285e70bda17d430f861b011a130c36b874b0f7a39247ec8a37067a297a519c04d0c42091c199861924ce187c30d84bf030a0f441e791fb07d228cc1b692950e0a0ae433c932e9467013430d86210986023412386190bda179c30f83d1097e061419992670dae1d2c3de8e2687074b0c84c404d809a01ec123860707062dd43198637054a0a741fd8ab121ee4b745198d2b04be350c70a8d55041a34ca70ac21704163a52519ce4914652dd603d8247009a0e0c70a8ab10d0a18ac0a38b749c2b091c03d84bf009a38541c186db25ba39dc7e68ec31d5634ec6da8eaf00ba40927e6cec31a76085c7504e7780f6091c026838326ce43dc25f8e1525224b744514a698d0629a270ad1ed066618c42bb85830de21bcc31283fd24ce121c543d2f9111929a60e58530911b141c11f93a8870712fc8f68411275a163c1fe83d107a622343428a86809b091c04684c3258a01ec25f91ed048e0ccc04684c30e9617141c1840107f60f5431b8a69009a09c269cd1ff114d0e0e03d84bf0706091c261808d0e96171436b91ed030a2ec469c8637054a0a741fe90f708f62954243944f14d234ac7248e15072250f47fc4e158da631045384a69835207245344a339e6a3cc46e88d511d223c2413d83ab146534e603d8185097e091c26186d7011a1d2c5d8838325ba4a44a278fa711452ec62e283330c6218cc2a683fd24ce11ec1e98858914f3524a518d54870701ec25f8247011a130c20893ad07fa11ec24683d307aa0ccc25f81850e96171442c8e7701924b82123c383048e01ec45386851a72186c30f875f17623f0c81c916a9a73091c4538685070612fc03d8ab10c621d7c5d88a8708012ec683991e6956312fc34283fd150f051c42b48a780f612fc123838325d64ff434584a50c5618641fe84871c2a215a1c1c247097e01ec04684c308220e0c342858f07a20db40a3885707fa186431082df035243bc69c823690af121c23d84488707104425f874b27fa1a2c252861907fa121c8b5424780f6091c1c18619097e18ac1fe83d307f6189442b873f0ba21a0c7e648578986023403d82470706186425f862b07fa121c8f683fb0e961c4442b81ab0ab642ec8ea907325f1215e03d8247070618b43128237114d0e0e30c84bf0c560ff41e991ed0c4a4eb41e885270ba21c441c144e387a20e0e19a83832252005c02a92cb23a9091e03d88570c4218cc31b84e3150e4b7439f949b07f6023430391110cae091c150931f1f4e03346a18ab1264e12b426388031ee62ec4203934097631c2c5d85327a64e2eca558cf311aa2085c5585327880e26ca123c4bf07fa0f541e9848d07f6061415590f7048e08d416882d5066144461fd8fcd8df641cc85d4ab19e6a3cc47848d931ba2354474883ab22212a1e25f83fd07a647b49d683d1111b44a499386730d06141c00b8db089c701ec25f88570c4218cc31b83fd08f60f4c261808d0e962954344888d07f647b40c98607289e4cb413c9283054241cc271834115623f346208b8a89c703345d984e31f9a31047988d51042e2a1a7e6c4071f994cb615590f7244e08d47ba8a6894ab0cd4390488d87a24eb473b8db090af215c4468591047240fc11b92a91a7206e403d8a549a7310441e791fb0c7a426c9e185e71cc634e47d8488d911a1044318807b25ba2952446c85700f62234996863d213617b40b98d2f12c54cb625f86f10c360ff41fd8487217601fc7fc9004a6530f541fc49639d6a3b0c69d8db5075a03fc4b1488d90ae01ec2c7863d213617b40b98d2f111a163c1e891fb21de4f0c993c2df02f642ea0b9d16703fa05cc85d48a985724a5242bc8a910ae18c411c81c3207e187c208807b011a130c3a59327097e47b494191d726a54c9e11c81c3046e40fc25f91ed21ee29a420050f79f6249dc8034a69866a11ec1ea872126a60b5c0c14a55819a3b0c69d8eab26e60eac4d248a990ae18c420888a7a5ba02347618ea11a763aac10b83ab14aa0d04534485780f6)) (q (ReplayFast.packedGroup 6 0x234261874b1136466403d412f809a02e430d80c507e60fd406f80e30c42130c145812f244e08dc11c90ab03860ad4123802d1b4e050436d873f1146326c25383e482db05ac82e41418c420234261874b0dae0cd49dc412f809a02e430d80c501ca18842fa808d201e04ba062c0b90c42179c2f685f50c36013420c808d098604ac0629227046e4a4495482390386050442c80cf1f7e009c28041418c42186c11c81c30bea4a4486b92a9046e489c2f385ed0c321d2c36b8141019e0cd4013818910be141c8e9903d0bb505062f685f510b23efa062c04d083202e4310812b017a067430d8619011a05b439f83f10666499c24c866d1a5e063426385ed0bea200c3c38141018a2dd2336c5e70bda17d48b381fd056a00849aa8501a7861af437d43f1811a013405c86210832067430d85ed0bea04ac42c81fd1a5e063424c80bd072b131c40187870321073e0a3915a80f70cd493385e70bda01ea0b6c04d083202e431085f5011a067430d86190bda179c261874b02da04be697812e831b12b425789d282db06ac0fe910b00423f0c42f4141804207f4697925f114904be0a080c3869a29d203dd1d300f502e602680b9022e013405c82a705460aa4319812f0832023484e80d924d60fec88580c31f9a515496e818d2756005c3bb816c831b0fec5b981a91a5622620b6c4b707f60d6c00b8219039e454a061c3fb0186442c0b6817b273d05b60c180bb0dda41cc16f90ef07a1030e24c819d205a131c0b689c501860cf44ee416d867e04361a28b40818b04dc0c640c393de0d1c50040b9825e02e406185912521030e097804d01720ccc04684c30186189454385770de21bcc07380e303fa031415a90a505ba405413940c5a666037c07180e701ca0ccc933810d04e60c9416e813d005a52dc43894b71d4221d41858876818701340468419025e02e431e85bd0b86030c06f80e301ce039439f84990666043497080c5056a228c123816d1a5e0e5444d802c872b0ccc0a1825b83920b620b6d0e50e2a0f3c7e7816c848f04f40ae818282db072410c40c5a34234bc06290590b5e40b426394b7100641e44e840c5a666072438982190d0a51547e740c399360ccc1fd8bb102560314061825b06b652e496883951e5502e6097873f009a106405c8591244e51ac954918d0c7a17440e184ff07a605b4040824701ce037c41d802d11463f34a609006848f427406c812b251e49ac4ff83d1200d05b620c863d2552174427f922707f63da407380e301be120441d802d26c604f40ae81348173091c64d812f0e7e14044fb8625009a1064261886f01c6037c08680b9096e3f34a2a920f005a050c0c1816d094e3f3c10c85290ba21c1c7b4845d20ed05b6342866d08c61d7a05cc12f0e7e01340ce8419048e18944fb850110de039c07181fd021a037c64d84c302da228c71883f107d60e5c05c94ac9147051c34291e7213e112c0ae8da682db1c4c8a8909f295a05b2437c3fb213a0364095926b13fe1ddc1e8839710b3006c00880ce8eef0fec1ad84b727563f348a98b730d064f52123c12f009a106431e86f10aee091c07380e303fa02ec097804d083218f42bb824701ce038c086819d0b06163c7ab84b72756483c98c831f25e64304a5b94b08e2700540a18ac68cdb051c936885707ed091e20c863d0de61bc42c1857707f60364095835b14664be49ea831f019e4bcc0128506825f013420c808d025e18b431982a905460a9c261874b0dae091c08b8712848f091c261866d0e951c560d590a28cdb0ad419a811707f642748858a550d1219dc336871505b205ec18085570d9d1c5615a82d703aa060c008919c848f130c3a586d7048d1c4e25b833507f642749478391091e0f4c7cb8858848f0cd408b819d07f642741ad8a550d1219dc12384b7251e454c2478f96848f1264123466d86b60e2c95183d10f7a1c52123d02d098e20343b6866d139e091c1a48d428cdb20343b6834f15d6193e1a58b8e848f091c93a831716c1091e4e792c1242504be261808d0e960cd436b804d0832067485d864f056a091c07180df021a326c09784b702d63f349c58389241e060c96e8143005a06ac9e8903f10de1ddc697412f809a130c046874b2176193c15a824701c6043464d83350dae106409785c504e209cc31e81c921ea0bec852817b280104be02684c3011a1d2c85d864f056a091c071810d1936039c19a84190cda18f409794c1200a1efc52a90190e260b6410f80ba8e270ad40bd82fe825f130c3a58335056a49f436b92f70cee1c4c71883eb025d1c5686d82d88cdb130c3a583350dae16ec8934247866a1064095866d0e2a033c45482468e2b2a1c2e2863c848f0cd433683fb06b6427406780250166091c312854d25e6217a123c3fb06b60cd431e8711255a091c80382368c9f0134261808d0e9642ec5e384190e2a1894451857b207e530432780e301be04347df94811eae416625b920f005a3f3609e90fa9eaf4014718464f87f64274095835b1f62217c7e6864e8eef12dc907851f0e2616743bb854b20b1228e85d804d033a0234261874b178e535a097c3f120ee3d5c217812f03051c56026819d011a130c3a590bb178e0cd436b84190c7a16ec38885c519361c5411b82511f620fec07180df25763efc27c94b88e2b130c046874b066a013420c863d0e22) (ReplayFast.packedGroup 6 0xb9c0ef822d0de2118474082e703be08ac11686f109ca00ec72a44e585ce077c11686f10dde269410184e51dba1b6c712878c89cb077c115822d21a50b9e17386f10db61bbc08d89a503be080c2c884611d363d641ac83990a963f7c1bc8da3086200bc02a8e710f1a178451988570a320b943d287ab0f5a1f4c41b900d0cd6139432290c1005e01840f3808b04f203e421084b30e261b642fb80d10e4e1002173c6f10dde3d6436d89a503be118410183990a9634d46a78d3f246639c416382e70f631ec481a446184463b320efc6f103be118402a804b0a96271488c8ecc938b0e6490288919aae3ca41d18f3a88c3077c00b80190236152c1cc859b134a1bbc37888911402011c0248a4b21621ac435f8461252a22348a98507138a044c31482470555271616f844b138a3ab41cc8f591c1639c44f782c708662c5a525c9c51e5128ce16282c71c19224608d854b0732166c31a865c83bf046c2a583990b361bc40ef8891140218d47664a019aae3c5c1d48f3a93bb00d43c649639aae0e7c78b41df8236152c378889112c627140ef8ecc938b3c5c1cd8f3a92c71bc479490eb023642c435f86b1134a1bc4088854b0732166c20c90b108c20d6c4e28963252927168a9896391ba0e644f7489182360e641bc488f9122224c182888e8e2b081474043df84be43ba0efc3c503bd0c862a38eb283bf08b487841b38cd61394883411b8de23b340dd81230a96162c0dd811b21621afc9ba858920e606cc0ef83210b06148c37786db05620acc87583df005e258c38a8ee892c710244b247159cce3cdc71c94d51d21046e08d86f11e51046e3788ef90de21bbc0dd8ecd02463d6437885230b06162c0d981bb03be152c2908f170736046c3d287d30db63b347388043056209e43c6913b05ca271208dc6f10dde148c29081b31e2e046c73880431d521784764411b837606cc28e85230e2a049c08d8e671e6606dc6c947158de2148c2c185210b1606cc78b82b3049248fc73841bb8a421bc478b86f11aae1bc42c481df1df206cc2c585230dde00dc1cf86db1ce23d643c682e513dd06ce29186f10eee1bc4377851d0a4206cc78b8351134a0c842c585230a12152c7388f591ea606941028043058e16c42d98ecd1d3606ec2ba93750f4a1eb47aa86bf0fbe42c41b58f290cb614fc3aa43639f660ac20d9c1b3171a197429186f10eee048c1b181b303be0c8429085230dde1c540c093f508962cec188844b136e1024454ce671dde228e1658dec8e2b060438a43638de2162429183630eee049c77c8e71040a1c5402390b51d351c5629086ef0de23c5c7ac84e18866382a1b1c6f10dde0d8c36d85210a46142427043df8476162c28e8523243e0f841ef827489c339c478b8f591df2010c16384e11d1e06ea32ec6f11d990d8e29186f11ce2162c2c186f11df208446ab8ecd049248e20d9c1df0642162c28e85830a46162437786f1249a0fc438c84a303660d8c38a8b310622197238ac4051ea63cec7668e710e2a092c8878421024e34621b1c963153506ce5558b1d036639c20efc58916f6162c2c48a630de2162428e81df0b16258c1b1465d836639621b1cb29249a3be4533830b06c61ae4926834117890d8e5ac924d1625077e190858b0a42147429185890a12152c378836316f627740ef8a4111520c2c58941df93ba1bc42c485230a3a14842c5832116f619741a081de8cbb292c1828ee11dfa396c2d98f9e83bf277419086f10a961bbc2c485230a3a14842c58b7b0a120c447548ee11e023bf472d83510cba16c40d2911b0fae37fc3aa8a331d0e077c5008451114528ce96b8fa72352370c773828320923bfa500c2070a8e35148588ee693bb162435c8bb30b1227461a08b7a86c70d8c5bd48a99dc23bf472d85b3008647ba1b1c33b06c5228e45186bf0d722eea451cb530d6e2d6a1b1c3630d7e2d421b1c3630d722d421b1c4ef0db20ad49aa8341156616cc7a943218b16160c2c489a5064229945be830b16aa1ae41a08bc086431bc42908f1706c6269445486f10dde162429185830b16152c4e886bf056a0b6c45182db06460c84794877707363b3479d8127212127467388777040a27169ba8e9a86c727141b189a50dde148c37885890b06162c4e88d57073e277452889ef9e5241cc7d38e4505d23a6a4eec6db05ca274e7ac878d1ce127463778523269e22a24e2c5230b06162c45489a5138a427c53b830b16ce1ae41a08be6938b427c5c949a58de23be2454c5831666160c5c486f11152258e1888ef89153162c2c18a6e91470c74839900705f521de250844490eb12c48aa487189021372437c9ad080e2eb2424c84906d5217e2058405134920ee03a81fc8eef3be473882111aad1c5673882111df10f7e18f858b0b120f641f183df1c8e0a5c35f90068e2712847bb466da3c617243838e2c8bf70ad488b45e7907e1c2a2edc73f286d14062fe84bd07ed0fd64b183fa87e30cdca4143e582364fea145c13f268503b607693ea848f17ec55f40dba3ba036a0c6d3e9229d050624b8c82825f0dbc4e0802c81c70d1c56b40c5830e515a05cc341067a0cec573407b9a920e9c6aa404d8172188430d8619009a031407180df025e4a448078d2f00f6226c199926723322dd203dc0b90c42186c062812f2522403c69783330c32499c02680df01c6))) (q (q (ReplayFast.packedGroup 6 0xe941018c81052200c41b0850b0a1a343c13191f486c300c442340938126110c894429196a2157c11b829115ae1c04285850d185e343c12f89f68523080c001884b19020e9486289628127024c6404263a01a176440e860709bd024e1d280630406098c0198c4c80072b5c299852f06b22d442af8237196a080c383848d065e121423e8703065206a40018bff1812069c70f855305fa306460b86e105d6202460d80930bb22de44758c150a16168c472881710221a8c1c88b6c81272b5c2998b5104060a943168fed182a0b0c47291331035000e5a8855f046e000c0498ce10bb218b46734093800632d45a8855f046e14bc1ac8707091a0cbc242847d0352387c67d82610bb23fb431682c31776323c4208d128007080c65a8b510abe08dc0018cdd15ae121429781a906b211f4383848d065e387c28585331a023204370881f0129000e30385d906c22acc3048cfa800332d41488001045233e2000c2910006024c640880b0bb21754370853710961a6c1018061012a1edc3e9900d102a239442082c30002172c66740018bb208a41018ad70aba3fb412f8c2d0062000404583ad01f633bc1f18c4490171b8442582030c0e0a9440584df075a0eac1d28b6f16aa331c31b8cd896ab2d547f64b6f98fe31ec8908c7c90171b8440a881b103a1f4c6ce900d012a315402f82ed0632172c1618fed18f5024e00182911096080c049880b15bb32243108c8e9017202c030885507562b725aac2c31081024e40585d916aa142c0498c8696ab1b8429b856d102a1f4c5aa83ad012a2dbc6444b5599020184422480b8dc214dc30385d90126321c62a8c890a16183c02f8b6f0ae2205440e8dff201a202c2e58b5496df0eac1d28b5595b231f22ecc7070e021762049c06101261f4c40a87b7201a1b8429b884105862d5442280910002409c284802f03b2098412f8c2c96ab018404987b7201a172c56ec3a515652b662a98ad716f92ace66e8ccb19fa154c56b484b96a2303a404c7070e02181c3048c150bb309849f1431b87c2305a001c29104520ca417d8b510406000c6078c810636155c68045cb8756405a18dc06106b61c1c382870303522b5c28385090a5a0c6c67c85d90b961b622eccc651a221b8c92345cb80c21c142428703091211a436886db248e317a18dccf90756332a001c29104520ca417d8b5104060c6c56b8be71a4a1c1438185d90006304c5ff8c19180e0ba4368850f0db607a2001c5d90006172a2ecc7050e0631846328c5b18b22b1c36c86d108a21b6c1c2902113dd000e17480031012416c66f40038e0a1c0c3da87b71ffa4034001809108a200dc36c8cd48b971c143818c8518fa323463d86d10a1e00dc36d8846863732042998b511a4a0a441148203063615446858c1918ca33941d2905b0f6e1f4c80688150002024485f8c310066344412f91d918a10c6e2998b511a4a0a44114832905f6080c381855d06360ba45fd8c6118b60e942e586d3204617622e5c4850912119a18dc4850912119c101853321021f4c40a87b51b3a13ac1148b510e0e1c0438186d30db6337418d827905320a842e5884b1566304c60b8c1511cb142c304856c909714cc5a882031096304c8138c14909713ac299884b11ca0c6218dc7030da61b6c101853321021f4c40a87b7201a1ed46ce84eb04522d442ec831b0c0e0a944488ad895672d4410183a506322acc1618fec95b32d4410184df18260c6404888e5858600bc0ec45d997f631841d290bf18ce1bb4631431b86360e64846431b8e061b4c36d88e50bb2305c68483a506360d045ad45d98e0617644488b5a8bb317644488b5491cb2b64448ccf9074a303a148c32905f62d441018485091206a411b8523178e2394299857f0af615242a6846f1a02349419482fb1926325c19682910e06224462a8c8905da115456e8b6f0bb22db2448c0930f6e1fa44488c5695bb2b8c56e869d15cd23960d4832905f62d4411b8523178e1c1c3828ad70a0e0d6c19482fb17ce320c2ca8cb519020d6c242848908de317c38182e911e62394477869d1a01320e242848906b611bc19482fb0e06236c48a89190d4a32f464682e918c92f9e6078cdd073e332a5e3c7070e0a1214381854b0db247942834bc199960e9c6754bbb99821b846894b7d87c2331a5baccdd073a332a5b9c6e119692d661db837896a3089c64e4b3b8aa6329256bc7070e0a06a41ac852f0a0d2b1e29c853b18f92afe67d921119d52ace66f8ccd073e304a543cd91073a363a533c075009208740554a338a561c4a500c9ad0b6626c24f7c50f073a3fc24b1c53b0ae122460368455070d21263778fe6906b182c2d1824b0b6d1976192942c8a3716cc0a041df8a36212201dc6f10076077c32e82231d351f164b18f2880771b6c37886ef134a077c01d87c504060e642a58f171eb23cec33589631aae3ca401b90731c8a0ba4766878d246639c23e2c4030cd6280201dc1df0de200ec0d9c4611d3500ee378803b036622440ef866b845a3b320d9c6f10dde3d640d981df1ce208a476641b3934a1bc41cc90731c8a0ba40ef820302361b6c16385190cd60dec21883190f8e1f1441a87d30365271619382fa8cd700bc3c6464585d2230a272c05505cf012c0c1403b87320b9c01d9249073241cc81742e782360de201dd11f03be1bc4173822d1b06) (ReplayFast.packedGroup 6 0x143c3c98001091a12141b38fa9102e32c410686e318fe42644fb8cf093a3000c64c43cb8a1e1e4c000848d090a14b464c800321da33bc61283670fb6208c1e582490b6e33c44fb8c7f041a32c21e5c52d000207540248cb1042e302a142c2d706fe4bc401e82d706fe0a1430d8cf4850b1c1c2a4848d090a1c0c30283f9050a326201ec2d706fe1c1c2468705090a1c0c0d48b1b007a148c2a48507079618141fc80f50e06103649f834d10f90f2e30e861b195500f658d8ccb05ae00f41e58ca116a2341c2898793146e321455981e913a230aa1e5c03d05ae0dfc3c983cb078e2eb21e5cb1b007a0f2c51b82d716a2253c1bf8001091a12143078c87041e305452983f887970b5c01e8b511636332c1bf8793000229dc8078b5b217a1f5c3ed8dff0eba0f2c0418b531dda10343078c868797328c1e5860f175900f658d82d7000200f45aa8c77000630ac5ab8b5b18392d5658d8b550c42328458d8b550c4200f416b837f091a12141fc8b5b8002403c6108c75009e253c16b837f0002083c6008071021648ea5aac03d1636253c16b837f00021234242864313ee2d545ab8b5b03d2307c1078a5317ed2d6e619820d18752d5e1bf848d090a48aa5aac37f091a1214615810f809e097c08783f8807b181c58d8ccb129e0b5c1bf8793000212342428b5516ae190c4fb803d1a0e321428989d18fb20d9a01ec485091a00041bf82d7163627dc665803d217a3ea440b8ccb0a1e14e416b837f0f2600046238a5313a12d5e303803d000218846508c37201e31d41068c9296ab2c6c30c800319552d4e16b837f000203e460083c729a500f603480fd00792d46383870128d12cfe2a48605050a0fe258dc37f05ae4bc2559c37f14ef123473b4a7581fa1032001c7070e0214a40014a53809201c4089923a93ef403c1fc49ef8a924bc24e1ccfb18ee309a4a7c00105ae1c0c53a889b0f26298c1bf87070e0a0ca40d483c70a46141c2a7854b05fa0d1c52643838a5a270a16bc7930002253c4f789f7199632d468086e305ae085c1068c0f190232742ac85d90aea09dc67d8cfd070630fa16bccb50dc6340429c90bf102e20547d487d31bfe0b5c5298c4d181e2acc6408fc1220a317a44fc89f253629da559d05b1565188e3118a36957f097c0664a538a7244724f7c94f1a0233fc29689c30dda34124e8c9d10add253e4a78c9d0c6e34124a7cccb13ee253c67e850f0f26000465a8b73157e27bc40a8dff163632048078a52963701bc4224abf841a327451b8c80956705f462f4a51990a1a6c1948cb905fa082c1758a5094a71e4c83d8069187d28de383870305064eda4e8cc1b041e323a4b1c6db0dba270c67f494f93a227dc5b98ccb0a1e150c34d896306a61e4c67d86090b46426440a8a3719fe1bec323894f0ea928de3c989f716e633ec84c88171f52332c2878001225a31340208e0093ef258c67c49d18bb232724b1c963193902561058094938700043828701225a4ecc3474963902218d43808703081e1d3468248118f261c0c4e88bb28f270e6440887931b462f9a477c7070e02189c2e448db99ba303c1d18cea8f27236c038848500e6066c03a80010e060ca43c98cb505f6320462f82e9041a294c1a689c28f2723bc67c88db00e220441cc848d090a148c3c948ef91b601c42428811091a23bc6508549080123be46d80210e0e1c140d485070a4633e2475c6270b35236e0008049073202ac09283991022368c40f485599ba33e41d08abe903f332c66e839b19d520464088399103d212e70f8d00908f1b84656481f9b46332a2dbc5a30c1216da408c80b074e0eac1cc8c0f0002537467581271939202e67c88098352148c13146a38c3e339a000c0010436327234fc0371bed16d6383870506b628da1b4c821253616d21b0c7050e06156436742d7873a0da2001c2610ba100060018cf905ae32d42428329091206a4114852304c600042bf857b0a96160417e836108ca1c0c35188090d3e2d6c5a9869d1a251a7e381830d17021a7c68948098e062d5c5e18bb90d4a344a351c7010e061d222e5d1b1167e2c6c1848b7e86c306a42918263192e0e8c68287010e061d1c190c4db19d500060d4852304c608a416b8cb500022d44383870515ae141c1908cc3006e2f9c10187050e06172c1b086f119cd172e63e8ce5012a1edc80691f48643121438183290912332c1cf85cb05fa32a419085951232236c352846512290c8619482fd04061c0c64082eb11e623bc34e83208b97172c3788d048b971c1438183618d9e05ac3684321a10e0c8216bc00316a2304c1148c0084c71c1c382835b2875000e001884a83d3013c12f810f821e3f4a001c00316a2157c11b820305ae07a40319025074a14e4131836109bd098e1d28063204507a616b800316a2157c11b8cb50002080c0d4826318f6330c030853b03d202543e988150b960eb466383e119a2239466785d98c5e17622e5c53b10aa0d8681386070bb2333a0f4ccc30e0a1c0c66a809308c6155c83985090db20e6417281e884c7080c16b83ab0a1e098c806881d12c63202131c20304c6320216bc003196a1c1438086db0dc633fc296868f291a0b5c9d9426380c2172a049c707091a0cbc242847d19aa330c1ad8e1e800732d4001884b0126098c148c6e319fd098e65a8b510abe08dc001884b0126)) (q (ReplayFast.packedGroup 6 0x10cc1b543cb808a4b621dfc64904020be436a86d90dda3eca1c1cecb08aa38821b4d0bd074e43521b3c4eb18210d9601d8596811703ec04542d780be00d48fb42858d1617ea12fc5b3092e1c320f4c44722d21122090c6e3148d043e371878c81270e6c3ec911a811f14941ba843f087618ac388866d099e12f484540638b4a51142e440338aae20a2002c057000248b48f440018002001467540038d761192000c001011e44b46268003196a2b5c29987931b460f041df83b3181e33e466e8033042e018c3b8408f800644a4000800321e60c8c1949116807b2dcc68040058002000c0028cfb18063272002c03d011e3004000800321de16bc1968323011e09cc20180050126000c56b800121e6015c1ac848d090a0ca424481a907f21804038810b016203dc6d394cd26a604d2002c0050127000c1db8da2811f100c0018ad7011e20244f7408f8242000c2019129000243cc191848508fa1c043818329011e1374a3d8748811f0484000800321e644a43808703011e1a143a686fe811f000c090809315ae1c043818747011e00142a8810f17b10486000800321de0a7404984031b462b5c19483cf024215649be92bc8243100c0018da301260f3c894800121e60c8c194812128f612143818329091205fc17d84670da50486001809315ae14bc1ac870503524a542ae410f97763432049c0031b4600f41db8c0e807b100c0018ad7010600f46d18579012500f6041840300062b5c6d1810f0c1604841e78553007904862a48cfc821f000c20180011b46043c56b852f06b206a409088090a920012090c0830e0e1234197848508fa0f3c2da8e1f14a2342a087c0830806000c56b855f1022024e1c583ce811f183c686403d8c1e182c684400588064bc2001c001021e100c16b8003221602041b282d7000220240028083021e100c3c98120800700f464a810f00061e4c00282d7101200f4650860f0d3e3ea440b83ca807b000c16b8809000a1e4c01e8ccd190a00dc28980611c021f843bc8093011e082c65c409385ae2024002810f01fe040462181e9185500f6002803d18f6083c16b8809000a020c08784030f260004049403d821e000c30780050f261a7c7d48817244a00f410b8c78807b1e4c0028003021e183c34f8fa9102e48940008a6f214e14d456e4003800a020c16b8809021e100c1e882d71012001408784030f2600042468a63007a000c683820f190e442c2ad808120220a041fa403d85ae202400281a91942328c10785290b6a31d2002c03d000a202464b8005007a2024604913f0492330c291810f08061e4c0008707091a121438181a9000643b46708c230a260d9c3ed882304be181c3058b3f19c5097e383870520a6338c2a4861d125e141a002c10f080600f400080051812012412f8285024648ea142c10f08061234242924084bf00f464b4005800a097c1428cfb06b61c1c38281a90a52000c59d8506850b0a14667800319290a1629a810f0c1a1e4c28782850ad6205c7d490bd00021234242847d0912270a142c6db07060d6c383848d065e121423e81a919f633fc29486dd1095097e0028d0700063282002c005181e33e4665810f00ee100c000825f22160a141b2d01106370a045d842858352097c2da852d194e06a412f85b50a5a122423e8445021e183c67e82850866060462642858002442c2fa8bc884bf327467e810f0c1e32040d487050e0e0d6c2a985070a5a000423e8701091232d41068a6f14e6188422286ff14d629c432f8cfe82434e64049c3d114c5001608787930002182c0028c13180e14d4600809317ee1fc485e87db0eba04845fc825f17fe0a04885425f841a3012090c60b14e9024e08785d5080607a45d840059996024c2968cf9091211f4222810f06a214d428585a30f261c0467f800506ca246c5e687d71f521d5440b8659219500161a885350a16182c2d18793196a1b8c84c88171f520da40028df6812733e4024810f0c1617542d7835b08061e4c00087070e0a06a428381d50126097c31e838b1759024e024800103aa0924285803d0f2606a40908093108e426440c85b68243012400081d5049212141ad81a908fa1c1c246832f1c3e14d4285810f0f2616dc41288210fbe205c85e90cb12c630c2087c2d7101600f4090810f19862b64668410f824233ac087828505af00f466e4285850a0c6a087c12119d600f416b8ce3021e00f467180830abe1e4c0008caf042e0f343518a64821f00dc087850b007a1e4c38387030c0e325c3118c7d158e0184657884519ca154488a860485af048467583e119f9048664e8ceb02420b5c29a810f0c12303c2ec8fa9113e043c285803d0f2606a465a82170ade20543e988a119a614b42da8093012a31ea450c793006e48f244fcceb021e0484304853505ae303c2ec85a3000232d432b850b0abe1c0410b86e3113e2a0454286370dfd227e32b848908fa111468286371142227a2ecc5350c12168c28587930002205c413856f244a085c63c905522150f2e9128c7482430b5c087803d1986325c60485350c12142c3c98caf042e429c40b8fa906ce308c0908abe85af00f466e828580020a12087c10f0bb233ea142c3bb024a5372087cca316a218ac655403d85ae00f41428c2519320dfc2468485021d0a1616b894f199600f41428ced06fe0f2c67989d119de) (ReplayFast.packedGroup 6 0x88475741d586b60754730812700763b8c757822d1e4205fc0c08e2f1bea416c4078df0854f134421041d586b6049c01d82271d5d049e00c8021073200ec055835b06b207542228f051d5e3c8409383a71e3d075600c84f107ea0754010803b073202ac27c835b06b2166c1538eaf024a10da1fac01900420e6401d80ab06b60fd40918eae87eb00640108399007602ac1ac83f5088b0d940938ec3073a3aaa1fac01900420e6401d80ab06b20fd42228123086d11161cc84f109f20064010803b015648c409388eb04e222c21fac39909e213e42cd8019004200ec05583f52462049c47594ae87eb00ec1cc84f900420d741ac8437022618741fa44379d6a0e6c755436586ca3c241ce8f3086cb0e841cd8f0c80770e6427c84f106b60d64267877123fe00ec3c9859a8077133c1ac835b0ee247fc3c9835906b61dc48ff84f109f20e642cb86db06ca1f642ef86f100761c8c21b82230ee20d6c1ac86a31d5510de3b8835b06b211147938f251d1a191c04a82eb0a8a10da222c39f1e2a3c4c74485430c8e02541758437a8c21ed201dc35906b61dc48ff84f109f20e642cb87d9088a00ec3a3874c80770d641ad877123fe13c427c83990b2e1f6437885df06ca00ec36d8203088a1d343848809086e0e7c7938f250c8e146473082291d5d10de1ac835b0ee247fc90084cf08062f9c01080191e0a3c5478986470a32397487a84d51d120b2417586ab11c212ac22984951b3e422421b4519806a178428c82c70f5620dc333480986b20d6c3b891ff09e213e41cc85970fb21bc42ef83650db6080c9008be705ca2024789880b13ba3972405c3591e2613c427c85970db6008400c90f506021354164817b1be52026172835906b61dc48ff84f109f20e642cb87d90de2177c1b286db040648045f38021003200dc1cf8f271e4a1e3473090f506023a34419817b1be91a8e1cf8eae89ab3c544208e88807700ec1b2c77106b60d64771839f1dbd00ee101835906b61dc48ff84cf088a0e6427c803b073e0d9478a8809044648cc7448e5d012a00d43d98feb0bc23c4c2ef86a309a920263b8803b073e1fc61ac8eaa86cb1dc427884f906b20d6c8ff839906c91a8e09484ce807713c41ac835b0ee247fc27c83990b2e00ec1ac835b0ee247fc27c83990fe21a8c79247f186b63c9c3b883591e0a00dc27c91ff0732080c2678eaf044648cc7468e610c0202523c9c6310f891dc626787710fb218c43c947d986b20d6c3e247478cfa1d1a0efc04303bd1e4e1ad8359114d1dc61cc84cf088a10840948d3a8e8f0d641af947e8d47177c3e24659897a1dc226acb4710d911161ac835b17ce111426784d186ba0d7c26844cf86b60d642678d491a9a0e6c6a844cf86b60d6432c835b06b23c241cf8f1e888b0d6c1ac920118190c86259920e81cb0394190844489530d741af84cf09aa1242190c35b06b20c84254879319b50c861ad8359103e100c19044a986b60d741ac835f0952292c268c4d709a21242300c80f0bc1111635180e5088a0e9c1cd83a90c020d6c6a68f21045a3aba222c6a30c021114072835b1e3e0e7c1ce8d511e6208b475a46a386b21114784835b06b23c1430080e507420e8c1ac8d491e1a08b47554601888a03941cc84f909e20d6c010801906b21804055811114961d1c7848f0507421a8c7864747873213e4278835b0e8e0e6c1d386a31e411d1e1cc84f909e20d6c78f839d1e621a8e9cd859a8c03111407286011aa20d6c351839b1a991a8e1ac8d488cb30ea41d18f048c03039444d808910c606742fdc87d067e23f22ecc2b5066645da222c02b088a247c20185d9100611c22ecc3590cb111162018431005611c44018445083204a44978f73244616bc7c486a31c2a22c2222c44508621c241ac84a70346061425f8ccb1f19111620185fb100611c449440e5922211142ec80e5128a213c300874681cb03943ec84d709b23cea3ecc0e506421f642598f8c8fb333a43c9c4db1a050c861908d048ee30d6c1af921c8bb31764222802a8c030d6c1ac8600888b0394238844506b2200c2fd8792888b111425e84bf08191116072844500561dc424f870906b21fc44018659094e1f623f8c35b06be132425584ad1246487449f47e186b60d643edc59501520f323eccccb19923e323c9c659123d1dc607284450ee21e4c3848359094e11c432c88028f2724cc3c9813726563e0c48f87a110a63dec32b8dbc8f271e4c3c0c78110a11e4e1ac835f1ef6451432b844d123d11163c984db09ae11123c9c3591e16331c66284a88ee324441ad83590ee2180620986008ee3253424f870909e2140c1ac886d0e8e062c4278f910d222514428844b0f3e4a62072c0e5122100ae01580210032009c9e7475d81521662351c91f109e233a072c0e50d451d1e436818b11a51a8e201835b06ba24a447e8341067a12cc1fb893f0c0622f2254c4d309b23e32072c40306b20d6c1e383c901ca1a7c4018f730cb23dec48f865f0d4624ca072c40306b20d6c1e484a901ca05fc8f240e5895a12ac25784a908060d6c1ae888312960fdc1fc85f101ca252420588688d47163c497840b014a218a34fc49f098d19663c38f7325663e0a300c0a5079117ee3c38f731f0610cc7bd45d986b20d7c25085d92676111a2ecc35906be21da222c35919ae33642688f8c887f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x844116859f0de21bcc0be832900020c8c16d835909f30ca417e8cb5190213e4680417d80020ca419182db045a0cb4380854f07ca4dd48bf827505fe05f436e8cfb166e2a6c2d98b328423084460744f9840a47c2108c00118da33e464e8d050422088c101803509fe177c3a384f90eba1dc465e86ab19191dc601a874709f21d7419482fd00020c8c16d8cb519020b1c1758b128ebb32ec6458d1123ea395c04a44f9865241cc17d84f88e8f00d465a8cff19ba320486185e08d5717843d391f48bbf33e464e8d050c661c0438186f30e9113fe64e8d050e021c0c3ae8cf9193a341431987010e061d24319854d0bbe084411187070e0a1bc42c58f2b200a114465a8cff1a021aac64042118c66167c379874708060d6410888db07524104665421180020ca419182db196a33fc10884fe8ebb199c46d47478e021c0c391c66719d51b7600086dd18d631bc1648c488dbb313c16382cb18951a8e5e28b2f109e2eda27cc6f109f10c6e11085750635199e31b84db0e991966246848508fa12246134613800214442868c6e8bf7303c1d68cea86370c6c885457388fa12242b945198a5616d208fc11f019913fe1638a4089f31c14381938686bf28f451f830d148d0d6e006827304de02c47e441bb864a0c7c16c40e58b3e152c0dd859a801b00342fd402b862e0d3a006c00d127e0d0447e400d86b60d7c26094c5001a4ae40cf802b01ca23f4a08816325060cf445e44f188162252268c69b1f1512fe205847086d3143c1b4440da5d2081c10a8e9c814f1df40538205277d0f9e7da8f9086c7039c14a435d84963ae21acc00118d9029e73a82091d45003605383590019029e0068341014d0d6628c893e825304a41ac8f630dbe3bea1acc6dd0dc63c0a094cf011ece1b847b04021866a462a006c4ff09f2003409483590c0a00842098919068223da010c02103464c7c47e8341067623ca1acc021005604a420185d507ce0d640d19365289e23f421091fb0abe11c440387690c260cec476435982520034209891082530d74006891106b60d64094435d804200ac27f84f901ca1814206835b06ba12fc07a83f882530f2427c84f106b60d643ae83c681cb13443a3849901ca003432c81291286244c47f84ab0fc2131c44e880d0eda49d4470833f26d621fa094c4d109320394006865906b204a448a84ab098e3c5c4018787282a132c46484330cfe3d62094c0e50fc21464766836306b60d6409440e581ca1ccc49c46278e664c0a2a1c85f10dd146626885038e6a4d6a268c0e51271133e046935a89530c341a744539b660bea222c0011f0d10e619b85c50e3510de19b914a883b50548ae84388253048c09483c8883717cc14944178cfe0cd416e43f5856a4f1a1c1c74f168d0d9625d94c48643129422341e7837a0b7a0aac311069d049e0de80aa824b1a1495540a78bea0d2c45c402191fa049c01081e70b26163c05384a309b203944a888a5062e3be2053c021024e106c01081e709660c8430d84dc804f08ac0eb4021814e12cc1ad802106ba009c093840f07f205540928fb3033e03da092c127081e12cc0aa84dd09460d6c1ae83f9064213fc27c812482ab049c207835b06b20f240f384f909e205543a0875c82ab049c207832109660d6c1ae83f909f213fc0aa81258c0a03d40728887069a254a053c4b3001a13fc27c835b06ba0d6420b80a707f20c8407386050e76137408883c90249029e0f384f909e20d6c1ac85970b32107405383c8854f128c25a873709b905560f384f909e20d6c1ac873b0b2e05542cc41e786b60d6409381d5881e0f1a093c00d1221049625180e5122d047634b86fe822b0e0c757403b8962119a006c03b06b2049c0ea800d06ca08b421b40698946006625884dc801b049c01d800d044a08b40ea82031d4239e400c87a50fa640d40bf94a480330d64093803b001a08b4755822b1c9e0a9c7628203247e06dc1248d7b023a4ffa006c1d5024e00ec1ac8445073a00342298e5c801b003412482a706b20754222839d1e1e04941ad8019004e092c0658a86801b07541ac8115088a0e746e280690a7200ec0938203095239741fa800d0f4a37fc1c381d506b20e74093803b08a2079c78a845502fe38aa1fac359007e0fd2254c1d5073a00ec093835908a7089c75541e784060d640f384cf1d11079e3d287d300d214e427c850306b2079c81a827b05ca3c4436c87251e2d11160928359054e0754093820300760e6400c8f0d1e8e144c761822724a63bc47368e950086151c2228df90f4a1f4c883817f1c75111600c80270492092c0658d96822b0d64268844500760454229835b242e0e647a784a90841135637680d089a311141cc80210076045401384d101ee067c21044d183aa0e741ac84d107ce3c42268c279054e0d640ea839d1e1e14e401d8127040618242d184d11d1201bc83644d186b2133e1108eaa888b075422286370fe20e747614445854e049c01d8359099e111426882271e2e07541ce8d971cda3d1c12588b089a30a9ca294445824e0a9c22244cf80764024222c2a528a50496092803a87eb06046f942a78076049409383f507321114153862b1e9e0d640ea839d1e2d114e1ad835916ea33e2153c4ff09e2172438082a6888b13c431388ef054d0fd601d835b06b248bc90b41d58076049c1ad81d51d1a) (ReplayFast.packedGroup 6 0x1c040d181851f2e0cd4457889911f2232c18888da803f228400b801f005200949e740938126020c45091f30c6a042449284070152243231ad1f311421e0c3c3892509320642049c8ff01f247cc44c818111fa05fc0d58017003e06bc0d482b305f60c1c6b98d6d0412363431a90eb21d219146c380931b090c1e18388c50616230a47fc84b113247cc0d581a91ad635c41028d7691fb06bc0d4906090670e2441948f7881624aa16cc33305b123ce35b816511df37349d092b891db468c26e48eb8e7646fa474c73d26b5221619f888491cb0ccc47248e7896a46ca43ccfa12171210e43c834d12750b2e6ee8e4105963842373c6e710860d3a46dc34f0f9a1e1c8e8484ba07e233c43088af11b603046bd484791ce212c4238e1a90970bbc4258e7491cf3a9c4258e228e2b06ac0d48e550e2a3aa2472c1af03520b6e99e82da91c323c42d988e891b7005c0128119018d23661d38f9c91a7236420388e68c8b06ac0d48e671aea36246b48d67058a1912467c0a3207d22e625988b891930c141a748bd8f0e3dcc3cd941891130cfc1a0888891731d1492e48b187c211aa453c4a109b922860cf88a110f122962c8944c91430cfc47c4307860e0c4446a444f82d6113a44fc4b928c92276365904a913716ec397847709063eac18f85ac912b17a43954891860a0b32446c5f30e61221e34590fc910707b405d487f940225aa2dac2930b6a0a3a3c4c1070f12132243ec0010e0e1c14118944d03e20d6243bc1251b46427a437c51f1f5921b63c4810690d312ac19448638d8e1b041ac424f8182093c8e84765895a12543b2849a90bf0e2469945e7881e41aa24ec6610626179a20ec49d027210722fbc5fd0bee0d6212cc25904d20cc242ac54b0ca20d62425c2ed05d239fa423ce2305d6384a422cb4710d5210604f8099005920de38e847708fe1cb47cb85dc906740e47fd48278d163dda412d2d5238d208619b946f07e23eac2df8358903f1ae489b45538b4a154c1ac408b8c96021c34b405d80ba00c40454329892a131a191c3290e020c8c00082d90d2d206625890a0902f192437686d4902b12f41e985f707f91b3e027826705aa470a097c6d529a21b3a006c00d025d204600689c6901f003444647bd801a1ef2405c00d29992026006930c8fe30034a4947c9801a1f22338c00d0ce11f8600694668fb300349ee47ab801a4d4a3d3c00d28bd1e4e00694768efb00349eb4775801a4f7a3b9c00d256d1dc6006941c8ebb00347eb4747801a4de2391c00d22a51b7600692948d7b003492b46ab801a357a348c00d276903ce00680f28ccf00349884659801a4bf2311c00d21b917ee00693008bd3003495a418d801a06322eec00d208916d600691fc8ae300348c14535801a17a2299c00d0d79146600691da8a2300347dc4507801a475227fc00d23a513e60069174891b00348b240db801a036a242c00d1e5d0f960068dba86b30034283402d801a00b2047c05f025a1dd4047432f85460a5218dc04b16b10b5e10d91e8804f01240134291892e12b48f584c68423012c1bb41fd85421d320bed0e105fe07e2047c035209900f601e81fd011e05f40008323065231b465a85110426084466e83591fe2205c7f58df1189a42cc16d8cff09fe17845208035181e088464e421182fa0004636803d03fa023c0d5855f06461c0c19485b5200e14ac16d829109fe2cbc59686fb0d7e0d1c589403d83fa023c0be8d05000231b465a8ccb065e0c6c3b98817007a41cc62f82d7042100f60008c6d196a084c288803d1a0214dc2b8431b80020c6c636432f800231b465a82130a22337419783598e0a121438184890db639a401e432f9fe2205c18dcfa9223507f6047817d1a0a07f45ba8ccb075608461088c0e83fb34140be808f196a07f432b8291000206ac6368213063616d42938cfb065e08461088c9c865f000463682130bf6303c1f0803519fa178429a8daf11c90c6e2af8cdd0a7222441d0885519d60c6c7f5881711ca33f43118c9c863733742af889100020d6463641fd83fa32d2108c7010e06199c18d41fd8422303c0d5800118da33fc109832f17822dd42ad85b507c2149467e8cfb0a6a18242d181fd104e3fac1acc1b70cb20f9464e41fd80ea177413c8c9d044207f2197c00d000231b410985110356157c38387050a5642cc2da8e630a0e313442a8cfd0a6615646f88609007a2e7a108c1ab074a0eac67f8cdd0a32332a047c17d0abe3414000821106b208d434885fb190232d427c8c0f00020cb4246832f0646121423e832909120eac6368cff199614ac859808f20ae0b646268cfb04ea309c162824b144913e6000855f046a303c00083290646195c16d8211074a31b466e803509fe178427c87a520e61f4c82d8c5e85230a4465a469182fa157c0008359046a298c108c0010d22084463546918002084c1068c688ae714ec8004359993a05f4682857302fe0d62309c70508fa1c0424486910ba614ac22345df8dda174c7f2844686b30d643808703196a320462f905b0f663ea47f58df1189a42cc66580431bee1c8a2b9c00118da05fc0be82110c2634142b98cb51902317c1488a7c8ae71c0438186671782012c0c085728423084c1048c7882fb341467c8c9d0c660844116859f0de605f40c086dc89ff32d41638cfe82fb33e46828c9d0c66)) (q (ReplayFast.packedGroup 6 0x1f662bf81bd1ee222bc8a4823f0ce6045a3e4ce9b05de39123d5c2411fa914f611d82968227044c9a8400b8a7a002c1fd47a78816473a3c1c5250b4e045a00fc01f0f051e4e00f88948eeb007c4204553803e154a2fbc01f0bed1dce00f88628ee3007c410435b803e0d6a019c01f0065098e00f8262801b007c006476b803e203a3aec01f257d1d1e00f880a8e47007c404471f803e1fc238ac01f0f9119c600f86708dbb007c3f046bd803e1f62355c01f0f551a4600f87a68ccf007c3c9465d803e23da32cc01f0ee917a600f87728bbb007c3b845db803e1d722b8c01f0e8d14d600f87228a67007c36e451b803e1af228cc01f0d55144600f869081e7007c0794507803e199a282c01f0cb113fe00f85e889f3007c38f44f3803e1772246c01f0ae1114e00f853487cb007c2994359803e1462183c01f0a210bf600f85068537007c27f41af803e13e20d6c01f091906ae00f88288353007c1f24117803e0d62016c01f0059041e0359036803f06b4083801f035606bc0d480a711f20a6c18b811724d20bf437888848537007c75041ad820e007c38a413b807e04ea083c01f1d9a0a6c450801f1132212c0d481ad066e041c3a8862504e2233ca06429b9132007ca264107803e226442581ad066e0ccc46588a1035606bc0d4829b119e1d34118822f08a64d942ca86f1010605fc069884711aa216c469810711e106b6450801f1132212c0d681af19363e5c01287030dae0a6c3a642ad8d6e4ae214dc01f1149093e0469264822f237419d88f8803f007c08b84f301ce0c1a08bc11712760d2c45d4117822e007c14f8898822f007c08b8203049e007c14d82ad060e0674421429b803e0a6c279c19d09e623e227dd09d004113a61028e9c881b3bec74382091cb5093e274824f003e048c20644e9803e048c27444f3867a0cfc43944e98c6606a412781ab1a5510360d581a9040f3a6c73882071aad093e00f82a91131042620692e91c96083c739401f91f2093c084801f0bea22240d581ad2745093e00f810911ce13a200fc01f049e24d2274c1a301ea0c1e0d581ad2749093e183824f10ba241427984fb049e102c2828185003e13cc27d824f092e130c0d5874d1216224c25684c91006146c7cb88fd09d2323a28dc2b309f6007c27984c30e9a06a419988bd119514160848299115a242c256849289f7093c27984c30212007c482885d09f60a644568493095649ec48044fb860e042497a82b2860f0214279424f89e6130c084801f035e068c18382b3268e0cec42d88ab11c2093a183c01f09e6130c0d1810903520a6427d874d263e23944658307117a4c7227dc10909e6130c97a81a289e7042400f84fb09e614140d7851b11421d34910886b03161c0c31181a325ea0ce228dc8a1108913a61028cc0820f1daca3681068927102c28d401f803e21820e0c1c122c1016e02d82a309d10cb6877805308950cae22083732429016e02d85f5126612dc249832b01ce13a2195c425052a0cac7d384e322a90cae35f901b0526197418f832b065a176a499c425096e21f61c8800289d313a455445db848650a431186710b061bea274c4a11171124e9af85f503560a5407388a10345016e150859126be016c84d84150925016e2c882a109d217d4358944d00b621f431586ff082a4d7c2ed487d884a42748f187228bb717d43768641092710640d1405b85421644a2684e90d7e1aec358935f0bea10948db84b701a6039c2ed94530dfe249432085070ae2195c43e8403082210541f183dd193612440439155092605340bf805a8f8b474455d405b8f8a24cc49c805b069a2efa49cc9d5254e2812499c98f068a255a2edc74501ce2aa2274c2a10b2212dc80d89390bb624cc38382470b7a090c64d86fb0ebe50bc19c81ed09d20cc2499c93312730a844524933884a12dc23283910b2219c437d44e39f4e138a497c6410b4a190a495c075009214b422242f385e60cc23adc065015e1d6a494c7112075244e15d91a4804f009c89f8523035242c42a683bd0b3616749d5880e8deb0204489413b825a04ea2edc4a50cfa1cfc2ed85c10b761c7437a831d0aee3cf41ac49258236505a491c29d1f2920fe24b8661107e3e4241ac26704ae40f228ac515036e4b1c41a491f89721adc399872c922f12e448b491b8d7e508248cc685278a21da1aec35d1af10c8e382832284b3000412c4827894a209a16bc00105ad223e0c28f84887f010421f43bf8ab20efa2dbc50b0b6d0c1e183888e922f05ac5eb4915800244c2489c00121e900662508018922312842f3489b8e6a226a42ac1af10a924362509146850b0cd414248498a3e212247fc00121f1207e39d881e804f148c01348fd800231ca38fc7010e3d23de2ac92da91b712dca28477da7d21df2391c4b70e4523160a19184901f1b744074017802e5012461c2b91a5122be28e8e7a8bf70cb42fd47838972218c3964645857a195231ac42510bd164e3999244820b10a422340938576057417d40258e0250c200fc8a101f21c0400f833724423e5a00fc0f9002e0094063801e8053314c63882c5197d007e07c87830c8a47cc2608029003e024c47f81ab035a489c31a8593020a034c45793a5055d22be39a861d0e5d164e47b84070b2624323c1c8a11fb5191647c83411275042647c833d117500a600f88a101f2) (ReplayFast.packedGroup 6 0x3ce47d882ed1d2200247ff8094929b2ba45d942ef82ca4d7c09b82ef24ee1afc82e9425299e0fcc8de809d0ae10bbe09b84c302ca232c3a6935f1c7204b417786ed0de23ba40c18f371e624db441e8e9085df059471c833726be064c2288f3908d624dc7fc83911f6210ac748886700d60bbc39081530de61e547988ee90f6e0834801494b866e0e2425b947910be11ac23c86ed0d76219c39040b5816a0fe24a4ce9105d23ba249ac3c90a4236c2485c9351c6a1c2a463c389271e06c448583ce86170c2c463895c86170c44185897e928f130c3a889458842150c79d494387563cc24a0cfb1046a0ac2469d38b08ce108421688d2927f0afc8d248d188220e2446848df91be285a49ec1bd054a3dc249dcf910cbe0cec58b4303a01e0c0a49cc93916462e943328b9492733fd4592865f163d16f62058b88803f16f42e18773003e186495c45e58bca16b249bc47921fd24d64c3849b13690a4649a83411342267c1488980926b268c4df89bd093a262a498c197109524b6192929c86070ad4181492786820d2c4b8492383560f32136c23b053209b210bc217105121b64368470859f000416740e38696038a490c507085a41dc699491d880e2eca487c57d0b12045a484c3910d7611aa483c42b08d12396a0d88e518710a4633082909207354c6ca8dd291cb171c2df88e491fb101c5bd46558856195247dc16b22011f6e1c487da91af05a446b46958b8e1a5247cc38902d923d615d802491c712343b5858314d1237e332865f13d5235e0af802c91a71dd41e648d19fe605a49c548cd84da09c428e9142918f0c144af48858822221245fc1bb22b20b7a45dc1ed28b9223e15a888f289e058c8e69268916f03b40164889825a222245ac1bd1f5d2296069944e9113055c007cffd001d21ee35785e890cf171c2df811690cb156436c485d97de2fb45b64495892a067c5c2833f1411210e86d818287970f2c7a1449583462e1424a833b263e2d72410c16322f21ae48da4495892a2e123fcc17b0a311fde7fe80088fdb0ccc0c282b502c6513c9ab87471085085e10b93f68ec306f411a86f305bd0fd60b183f48eb71d149e046f78b221bda3abc70518691d4e3a987a486a70d4c1bd400b80161d6a0f2c00b03c9003e005800e8eab002c3b0475380161d4a396c00b0ea91b9e00587568d3f036421480f281970f2c0658fd32151146e26d8f16892b0cf45794475900620343cd949c886b4b4409743af891a20821a8c4bd06a10d5e39983f106a10d4e00a842e86a31cb4357851a85b70ccc0de82b505b50bc68a28fa10651002e178893111fa0bc446988890016223434d87ed09560d4448489030d96235c1a984cf118e0c2441f435391a61fb425583511206002c17888890ea2241c1d7885d11e90d4646987ed0956222447e800b05e2223434d849906a212741a988d1099e251c23a893486a7222447e800b05e22234365833b11bd0d4649b800b91fa1a7ca1a892d11a6248c1a988fb11a6002c18984f10d3e06140b2819d1b9a236c432400b88a20ebc47e869f286a0d440054353875e23f434f943506a2234c471849500171a7c47e8353121e2334490816526be21747e683890a3211ac128872500163aba1a8c8d309320d5c45a88fb11a612ac1a8869f086a25049af833d117d10d632b869f11fa061434386750bee4ae434d843502ca236c6e6443591761b9a1a8c8d30cae12641a8835711c610d43fc87f70eda200c25488d3095623f434f887b286a06744a384bf10cd21ee46984ab0d3e23f40b2833d250622923f9c42510e50bc647c82f112791fb64698499116d0bc634f88f305e10d56172929f108d0bc646983550d362484178887b12390d5634f88d309320d5c1aa92b90fe6234c25589030c061fb243dc87b124d24d634f819d10cd249e469892389320d5c1aa892109561fca43dc89f0d3d2186365888c8d3f218443d43af91a60d441a98563080a1a7c1d7485d86a62172485c5210bed241618d8182920314ac1ba48fd927a23e6469849906ae0d5425687f291ef12940d4871891e30af490348e78e02493419a867f0b8216ec41b48e58d761ac408b48e386ae1072470c42b25f123762d38faa9137179444d48d58b8e1c8244fc165113d234e4448926911b12f444648cf813a449404b802c91971adc47748c1a3924a3a45ec3931a6522ee186831311c60a1446848b38d964d12446c72d0e6217c43a84881911a1d4223ac475110212fc4018f7304be0cf445992f511811fb619e88c08d3f11c43f6880488eb12bc1aa8357092e11d4401869e892b12ac24a88b690f3125c43c8f90916f0d5c45ac3550fe522b6827850690d31d345a3445787863c82178c35706a6115c7d2886883bb077417848ab8e6e3eca452c8b71182466c45a48a186f2243244cc3751f9e14ac38c48959f260c4c7c0441d8cc61072444c8611111224e15a935c9113067c43d4885871234cc9c5930f085610b430d93370a660dc4283487387120d92435c6cb08d5218e052818290c30cfc47d485d87123ca242dc4b50e761372425c4bb22a9211625e920890870ad49e683e52201141633c8116833714140cd484193821462414cefb1ab2082c74e482184760c7415d826f1246013c016480fa9762f52405c2a5037a4dba404c4a30e411fc655a8a9b109e2aea3f0c2991a4d))) (q (q (ReplayFast.packedGroup 6 0x63c09c8b8282a7022403e9435039a11c41a08152839b0d0448e415390061e1c5e79415167101f626181a300fa1264004808924ca054c41582ef10064a020a9c089039a104403e926500120e241cc819308a23ca40b283651c8a11ac9c5842b02a60b9441841cd80fa00242e981cd12723d620e6c08926d201f400482ed032611440e68f3b05ca49dc0bb81f91c8a1fdc3f341f99c8a512c1f18f551e5214fc9e5407d8986068c04484c300121d2c2f886d7094e06146e692b9299201f4208938f090e0d9203ec4c3094e002436b81850e96373404485f12572532436386c10ed6007c2e9816500f9073624c8f7d080e11c4401880d0f0e3dcc3b681cd03f2505459e84a9163107e619e914509362b420e6c1cd17d212a45b441cd8e160cf449d8b0080fb0614490938b039a18dc31886a2801301f44998089084a00240428ff90d6224943b5407d8986068c0048089049a4da425b85c5086e0fc421c84790cde1dac29986bb0aee0e442ae863b08de01f4152817703f109360449369237211b412683eb06b111b604491b908d90936044834123722ce45e781650f2e200c46583890822217c9f8824d085a027c28348cb923a11c23cbcf7309362f82004c00901091dc602d84b7071210442c788d128f20f1c1b6853280130224004842523c2016c8dc87658d52038c5c746a986820cec5b14009898600240d140b5896e0e24208858f049a0f1c04f80b5053a188446843598eca2e62004c08906b20594442803d0e7e46e426184a708da002431b862b0c3e178c3544765964e213c5d446a9921222140c284b728f211ac699876b0dda2ac449081cd0d4709c489585308bc70f8c6e6446d85de0d044c0899b0eca2682177c2ef13710026044936900120d041f5c34b15d50d660b289090de2160c7fc842b0ed50bb619e8aee8013022439f84c3094e0594442803d121206148dc84b70d462474004947908d64c3c9c5848d0ed61bc407589210c42537c0e6944704e100260b28e39110a00f49b48193030a1b6c2288ee900123ce437883591e61002617686a90f2e00221accee90726199c35f88131fa23ccc1f483eb1d22252479a8dd1041a178a05ad1291b62170c84d82711ca202d2048c411071212dc442835901d64ca2044c4c301121094048846d07020e241b281a28c13012c82f45cb9e7e18247a04207840e0342236c4c30e9e1d4436b81ab03450ec625283d307aa06a4183844883570cdc2528425096e06146e6849107a60fb495c86c10d8e219c0d4872081230224261809107021fcc0d1409189860224042889f02ca1d3419b88e48113130c04885cb0112068c0b281ab011d022626180910b96232c3a7838901120ec420189af0ee211b42358725271511b624c84c702d611b23b8c473095e255420e895a8763022404884c30b961d3c1c4847107621dc423548cb8ea20cdc3a78389030a05941b28dcd11de11e4215842d01d61b1c36582c110ce1dd49ab87210ee6147c491482b8f0e3dcc48589b7282a26222e5c5cb07011fbe71a8779936a261c42789ba8ee31b2c23645cb8986068c04884c30e9e02240b288ef0d9611b42a1847088db200c40687870eda11b42e594151301172ea0a8987095225fa236c99b136a12a44c94091898602440d142ef9316213c4df409188da0e240b684b728f20bbc04484c3237e4d7c0b2836512124a340488479090e10b42018771271e0fe44cc8fe101d61a5c3ba8799079e0c2c4d2446d85de0e06261894485df130c0d184c302ca172c0b2890909864d7c04488cb0a8610843a6833705de1afc37686b110ce1c8423c8d331f62249c71c8949132d0bbe0b28909096e4724235893708d20bbc215811710ce08fc2d6820787e637320cac09d252d04260c393d28113130c04481950212068c0d5c38902d611440c982e507323ca47228153801201b42364109832a022426181090762068c047c85f0856122c2448479071211ac1cc819302a64c8c41886d11562152c49080eb013e023a0a9c85f0856122c244848708f203446e6944b1242027c46341098986068c9af81950762022494686b7098602442de840b06822f6a048c90910be11e43b88091251a1adc1c484b728f206aa048c19310be122c2448479251a0e241cc8ab124b62484075809f011e26940c18053040e3914794908d1d35023e692802f096e1144469912900aa0424722808f07021f9c3f58ffd0ef2054c048812d1a45023e6fd8e65011e353a0d5cfe10d2e1e64158944b1d8106560448389098606ac0b5905d032a11aa0d5c089071212dc26187ef0e9e1d4419b83b110be11ac23c8487091610ac21686c705821c94200935710ce00943b98721016e147c0d588d28fdf022426183b10b974a344a586b70e990ec6261931485df0cdc33d88d48113130c2a184211e760bbc261874f011205ac36588ef0345022626182ef0e9e10842a184510346064c9af816511de4a7c392938b06fe11c471c8f351d22201c2a087ef0b96252477480090f2a1edc883905b01120ec22e5c5cb1dd10bbe2a184c308423cec261842103464d7c0b288cb0e9a0cdc17792770d7e478482e920d284a0fcc07591bd08560e442b8832510ce06fc04e882b04e90bbe2a184c30842068c177816511964d7c0c98dfd03021d646a88ee91e12253c37889431299253e71c845108d6) (ReplayFast.packedGroup 6 0x12f41ab48c58e72246210ec21d125511be19f846e917f000c24a48b18e66239a437c6b311e11f8611d87e08deb1bbc4374517a45a1bd221fc517087d009e1158026811714ac04548378e6620da451c50f11b1222e2599270821f084c0874887867a0cfc4ef4885867a0d044be487d867a21ce1a08afc90d70cd414d871c90870cd4344871a82e70f5c0b945539fc2154a418d2f3022d07d611d81f4905705ec31a48298a9a1192405cee51e951fdea1292ee8dcb159437247f3809636c23cbce05041a37823c0c70727cd1dc603a817f011d1dae6da80ff1a7515ce10685728daf05a445e46c18c8218fc1fd851d07120e442ce4439887211aa2d0c5a10b311a5646b885e8cdf161c08b4653847e4c4a1d7c2c71145042625b83ed021107d60fa83af277111ce0fb8472875f0af40fb83ae8c77198c50c461f884a0a447fd45e38e0212943f145dfa2164bbc0b5886a8643109419045c58a3a508a2d0c38f0a9611aa27cc3cf0792148470e44e989de168224dc86708e71b34180443988561b4221bc4b7246a1b2c9d04411847a3f52023c04b008e111a039c07300ee4552206c183117a0c1a1c0c4b7246a1b2c45842ed88560bb21b2c1bd117d0bbe2c68db082e305c448942ed8d8a1912148c5df0891082e69d8ea1041639e210bcea11d86083473c40638662018c1608468841f1aec08d859a83f30e442a4938c8043122c0104177881a05dc10682131c9506ae41482171a8a083c743419b9cce066c10982051d25066e77582091d0505de2748e72823b13ac86c40e3987a11aa047cfb11fa211aa046d0710239018e244865306610086215865326ae045a004c40b15ed000e26181a300060024010806324ca18ec00484730041018e0d580218986068c177802100c6000c004817724ca26341a389a28043130c55484c30346018c0019265001205dc25b802105de0bb40b2808d087210dc34a867708f21b441c88d32811b23f493280e317322e9c0fc8ba880c7130c0d180210006023c0044021811a008400185e30011008600493ab0006018c010841108f211dc43e40638986068c004800303363f341c0838906ca126c03182911561126e00180091f9a059424d82b1118a146224dc7db0152210c3cc419b8986126a048c4bb02ca066a001c003011b130c55440038cde0024261808d0006222c0a3874b26964eac27c4003801219bc04682ef000625c41a589a2800719bc2618009011a000c3a585c5009a0bbc0d1818102fe05dc17686310c3e4bb447e8e3912922d02001c00301224b72351c4a5110d19be35184c300121d3c0d18dcd0ea21d1c33746a38986126c3a684c3001219fc99981a31f9a059428c4109821203ca2f1d34d2756178c35d876a8bc71be437e86830aee1daa05ac33b067a25ba048c58f01221dc42c780910169000e9d58333096e238c48485ed0722000c0b281691fe62ac431586371bb11046433924c81230e240268411212a0242103c68302361bfa0d5c0090986068c23985e30986068c004824f0346059425d842508ce11cc381820703561d4234ad3b1087210dc33b847929221daa318c333255d187e127816509760ccc26186370c62187c026874b03021a5445f880b29ba534c55884668d2b17140b28ff9126e11ac2158a5507221a243b5466f82ca3f3428c81c9266606ec34485db0e224bcc3b992b88abb0e249c5429181d61dd4148449b91e6068a177c4c303460024177855d0936093c31dc177084a0ccc176814702ca3fe442585570da250f415c92d28abb130c0d182ef0012126c261855d0bc71d3c3fe842502ca217c4a3455d85de1c0c0d584c309361d440688dcd05de0fcc498449b8986126c0d144f992661daa24dc2ef001211ce0a3812502ca4d2c482884a85df130c17781a288df0d0419d89f888db11cc19442ef85de4da42368009017205de93b874706660ad40bb91a504b61462236c2ef049e0022177d35f05dd101e2a6846a85df130c17784070e9e0024261808f811e0e02203c00923360d6619d833d15b50c2e19e8af885df002444988f301710bb6208838926be0594949836527e24e2c235938908564b94418408f87120614199816506ca023c23c8489056a49dc447932512410a460cb8747030507e63c0914482a7237427c40898d960c0203ed4250b22512200fc33708f210ac38e86951f55002626181a300fa1fcc26181a3007a01f40048089003e054c14885c5094a0cdc0fc82ec8523109425b84c30e9612640b28ff922aa1a6c14888fd0bc63cea0a9c01f00fa02249b482ef02a507e60c284b703f10bbe25b816522aa0f8c93b80b882a701f404481530b8a129419b82ed8e421a1c33a876b0a660e441fd824d830a059446d41f9894a0594a5e4153803e01f42128009011212dc261874b02ca3fe48aa839107261aa493b86c501d60fcc3b5848d060e18e49de941e803f01f46e680d301e203ac00f8307299e020c4cc88fd10d9007e04485f125721b1c360876b0d36373407580f101a601f4a1a84992636007c004830703f2054ca678083049a0c2c4d889af107e260a126c4c310da101c4078b29093a2eba0fcc3e31261054e15285870c7901f626181a300fa0224a1a8153268107361a089b282a701f404481cd086e11e44398152839b02240a981651109054e24c815311fa11c44018787163a)) (q (ReplayFast.packedGroup 6 0x1d4444680d10bfa10d419284bd289e1d1c41644bd8db6094e1298ecc817702ec44743f1837a12f40f385190cae02748d68f74840f081c5c5420b866642b40a6815b02f63e2c34d92b90bb6079c16e81cb057217da103c3f117360fc422f84950956131c40182071efe2682103c20707e2130c7bf8ba30816082c069874707eb065c7c7886c84170fd494f83f1215a4d940bd87610562082c530464f8cae46b2308c4ab13420bc44cd45d5861a002422f8495133212ac7d18aaa897f1d44766424f849e0c3222fc003049e0abc459929f1b9a034c7e684990a0e520425f85d50c22117c4cc4611a75e2a822eac96107ca28a225fcb49275e2972249c99f155e0f945d0445f88163dba1f2c40b0ec50d564c689612722267a0eecb43172a077452c43179f462a82186c0090c9d0c0e4a48e3884c31a2c9fe82611f6d00260ce8008855b0c3458a423d847a438a05ccf5b1df21b847a74009867a2b3419e8973067a002405c82ad117e2be40c288731ed620343b6802b09522b6c05d8a34855b0ab44398a8d049e0abc24c91d1104a1e1c19d8317100642e424a8fcd02ca466c18142ad95260d048e88b0d0f0e093c40184bf160d02e619e8009055a0d5445f8333030a02e4261824f0ea203442fe888d000610d47b58803101a1e1c3b684cb005604dc1928333226a06ec0de8a3886ab02e412782af151a126405c84c323a2209419d8787062e200c85c84951f9a059443083038a324a7ca408a30817302e445f83331ed6200c406876d068200ac2548b0f14762b9c0de8302817312649dd88bb0682209495380b9062e195c32f8163147609444208b02855b0cf4004818509862c2c24b82ad049e22343a88b0701a2102c2ea85fd105e16cc5498003066622fc21a84ab09920cec4018ae31ee608f4a5f865725fd0ab6004833d06822c320f3d3330ff20b7a03ccbeb250a2b22004c00900f20cf4566845f07e202e2004d3f3001201e419e8acd0816079c1a082ac83cf19fc0f342ad952e1d8c45280b883cf1ccc0688db92499002603c8009067a25dc4b683e50169002603c833d1136079c24a82ad152247443c388030956126400484c8855b0f9445880b883cf247c44980b882833dac24a407990de079c15688bf130612ac205833d15a6125c1a0814109922b5419d85af10062b2c3c386b902c645e439a82ff215a0c0418e8325032201e405e835b043609d2156c86f03ce0ab419e896c855b21bc0f3833d15a64a8454441e7855a1fb41aa80b5092e22fc25586070816050426485af10061e1c7b98e15099652fc15881370cae079a1aac2ad0fda0cf419d8ae4855b23dc1fa80b511ee0fd430382af067a244c20582ad092a12ac249833b15150ab68cd81650d6e0ab41aa85d50c222a2a489c97b152a102c8e7890b91e612ac24a48f7867a22ec1a08a97254225f245dc341161d21be19e886f11372b3c1a092e715a921be437834106762c241fa8ae090df4b9c43946b38d6650aa103d26f040e0d423c9cde9058a0b2472991c31dad1cd635c871d82ba510a38cc015002205e234cc739102a13cc7fb407b80f635420bec17d05f51a462a8811686c70a8c2fa83628ceb2164067830716e117ae06e91d68b830c7417d42bb857604fc8b142fd8e6a226c2f582fc8a231c747d585250a2113fe19282b90b690f9639f83e485fb226c39a88f70352170427f82fc8b43226c39a86910d321b243c94481890206745054481867e2e1a143c5a10b3d08fe25287210cea08fc14341c78e6612020b3c6b902ce028c14f948903da449411788bb235e03740e3802c8d271c54a1c9067269104f609e8143005919ee2f4872e8903465435c8693090211dc2ff85f910de045c33d948f0e3120e608b83d310712416293844a89ff13fc86f41c9839200b247ec5f324aa1ad496f48f59f9e3f7c32148f189fe1cc2477c29f1a4d239e20781b091cb0f6440945c7866e171c28f87208e3f0fa438f48e38722045a46ec23b11e921ae06f802c908700244b946918e6a226c43585eb89d617aa33ac6750d0e1a423c9c6c309fe0bf442145eb8bd61e4a46dc0c115491bde55d91c7136116ee120802c87cb0cd433f924d056a17042dd92ad07ca1bda469c2a103e24fba05dc337056a4d5c05d4303856a0c0a41bca6d209516fe073829f03da47020e3c1c70bd10fc619987030e6619fc92683f10b7e20da129c185066649bc06884f5259a154408b84350c92094c97f40bb856a02ea181cf730f0e4b8a11ec1bd0e060ccc44b823d056a06149ab81cb039213fc35e92b9060642b205dd15705361b240f980ba8dbb171c38885bf0dba437c348489d848239aa22fc2b5030a009411e833326ae117a231c325063e0b7222fc67f26aa500c1f286bd22010f361a0833f14250dc619d833f13e105d607a88d282df0a8453f40a189764a0c44e904b0c0603d468e940b02de05d4231845f08420f4c1ea802d0ee6028427182b3238102861b880a10b1a0f3246cc9330ce117be15085ef27c1235606e80e181c200b20fac00103e9234e2fa919e8d83039c2fa84190d81234618f91ba83bb0c3c0ee408b81161bea0a4c68d02924fb2202ca0d080a280a00fc425003d20d60c394748aa7000441a44f780824192169c4f70aa5083e107859e859f0b4c16748cb866624b225ec33322f9115e1db845686af) (ReplayFast.packedGroup 6 0x275a0b7c33f155605260b7814903fe001c10dc341142507fe0b781fd800e27ea0a4c4cf02de126400381fd029227ec0ff821b10064a047b58a1b035611ba10dcf7304be0d0451041ff800e05bc0fe849903fe130c255927b141107fe00384c710063dcc12f8a0c8293001c0b781fd09861d447d9830d0932131c7d0814883fb05bc0038a1082df07f424c84af098e200c7b98787031e04dc0ff870b0e1a195c2d7833f002e0a8c10d846302de087e1a68b8e82df17cc39c919102de23f210dc33f06a907f60fe81ff867e2e320fec499095e131c4018f73067e097c5c441ab8d7e23ea0ccc1ed25c9053615a8883029a4a1a0a4c36505e245144ed40e9856a461c026813c8123133c1f8405da4fa1672026c1891139005e26181a3000f067400b800701ea01344108c29215a05840bd82df08c60174648807980f2086c114829710f61bea03cc293051e17e410f84f30df5017615981fe809b19cc2094017800e005c26180f526c9005e0038017066a013403c805d215a056c0b0817b012203a495c85ff0bf20a6c16e82df057215c2074d0ad02f60cd496684f501d205241288401053505260b0815b030a1aac32e8241086903a619a84c12726215416e4091a15a19a419a82b30a0a1a2433b85e90871005e2618007002e013403c92cd00ba42b40bd8091029203a43a880d10bd219e4128846310ae1aac0668fd481d317bc9b080e9102e118a0a4c05d215a05ec2618017009a01e49668fad08c649e4074c2a108350246003805d215a05ec03c84c3002e013427a92cd1f820244192831f0376118c9f2882d0c9205242f48557087d02469ec82970be60aca02ec0e901de04f4a67404d856a058c8c390ad299e03a409e4017898222049374007a63e005c26180cd009a4a0c9af91f901da05fc35582510386444c00386730d0a01742ca92dc800f0134941817f26be03d4101800680f305941278090809b005c03c928323f205fc02681990dfe1be423193db052a0aca0ccc017250605fc026816123f24d7c07a84c300f2073c25384990d0619cc191865903320f4c08b81ab0afa15dc80294868357125425586fd077e155c0d581fd07f50136261804d0e990a56a67818327b23f0430e829683fb100c0fe84c880f30334941935f23f203b40bf86ab052a0b7c1968078852b4d7c24a84ab23f203d400b84c30e9601e422f84a903760a5c7d383fb08061ddc14a44a9a6be01e422f86790d1a1254255928302c203d400b84c30e96061400082d505a2188c21f838b1f4e40140d58e49052910fe558939d25f50e5621f87dd09ed07f6401878708b247445178347144d017611c823503fa1602003c017032609e424a84ab09861d2c1ca8ddb1aae03ec003805c81233f34048439589320e5214ac499052a13220bac09f0305005e3808335002e0ad40b19187112e0bec12081f7027a0b7200bc0170cfe05d412892830d560c5e06680ec83e32e3c1a38b4082eb005c33f833501ea4a0c0ad81610a0a0acc0f8873f0bea13ea00bc01702ea0a8419a91f91f76234c19282dc82eb005c9af8317080601e43fe93fd0c5a05d203cc495095612642638803101a0a549a087870eda01e41a391d115490c5e9af8495002e11c414a83170ffa4ff4316862b02e90c5e406876d10061e1c255934100f20d1c1a0831680f301e40158b8e852b20343b688030f0e11648e88a29144e12a451641f18c6e18bc38d4017866a1c04261874f0ffa4d7c00b80cd01ea4a0c07686ab04a24c943448677064a196414b81f10f7a1e0c38b8198802f0acc19a84c301ea4a0c8fc93db02b605840bf83250482090c0dd8505005a4f3400b90ef0cee196414a919f1f4e153ca38414d829a1342308cfa72495104e34184128bb71ccc9264413882617a406845d587463c822ddc76b1d69001e3bd80068b03219437e44138d0619cc37684128ae307142f4450583fe141419294028a0b16ec0ff44bd8b02163408b445f8d1a19e432c4149a80605242824199830a066222cc95f068e25a216ec1850d5a0a6c16e4439a7924ae2209c5e9257110060f88f7487eb10e4233407980f226f21f8c4c324f10d9650a825f13b10bc612f8a1f05e228521aacb8b095e0bc45c1430d895a284a129c87701bf109425b8389082602941e4836f0d2a0f5406f83f88177094c1a480ba84c30cf44fd425381760cf400489fa849f050c0c1423d8402479a105c4ab1f45081e00480848177002405d89de83cf05ac0eec6cd0602156c23540bb867e2baa004c0bb00122baa0a0c09d0f8104960608a9a817702ec0048b1c817706742ea8009061a093c4cc80bb08be125425584c3024a1b6c0a093fd0b5e16f40ee9259100e1da45c4861514ad07763fe8147066607720a0c14702821d441294125817604945c541dd84c20d920a0c333047904963ce814706661304a3d8685024a4d2c99982b910ae141c2fb88770ae20ecc20040bb88be12543818185040e077430881410176081c22f849503ba2634350929f0c22266c21184ab100220143fd8767041611643a3814d0db60fc4158835483bb117c1038703030a130c25e80bb0986117c1038495093242e440084bd100a1d9c3fd87c3253e07743a381e70816034c1fa41e786862d220eec6db098642b49b2820b029a056c5a186a103ba06f40f3864f046912f636d8333030a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c015819d0136028405a92e7286a03d40cb800907c6212c03c849480b317c44228703002a044499a86c90d861efc1fb8f69022e121c1b9844d0a5a016203cc4ab09321314401878700f2473c04887c4816b17c4422943525ce1304a278dcd215a4b340bd8fe710ae525a050c02b033a130c003809b01420abc09784bf016a03c401580eb060e048c0ce80cd0a86130c003809b01420abc2608703030a129412684951af63b340cb81750a0e0a2c15d8429253e112483b84910d0e1c448e1811507a60fb442a8ec51c9e029c28a8ec6825f0674066802b0246150c2618007013602844218403055e00240a480f101d60c1c0a685cf026204bc43f833d0b7904c61b7809f028204c20a6c7330cfa1c5448283508293033405082af289e4d948568d15253e05ec9ac81310d56465c18f85930b9e21fc097c7931d49048e0ce84c3000e00ac04d80a1055e048c05a812f0ea25214068412f89821c0c0c284c3094a3ad41ee88ad01e203ac1838421013e533a05ac19d019a130c003802b01360284157944f26ca4dcc05a4123813600ac09181630e6a45e4a278507013a05140c141238056067404d84c3000e02841578499113e125425580cd016a048c0a681488247067426180070056026c050889f092a12ac1578123093202d494f85cf019a1084097814d81a603c407581970f120c1c7c7412fa6ca42b46db817b26b204c435581d1232e0c94122814d0dda04bc279414da57250a42fe85f7121e19c4958413186de112c0e98058816b02d44cc41238e661a4a050c0a12096180c7d980f523f24c7c94180cd026205840ad80ed005a048c27a8751029a4a2c8c9414d894a0dbc225844703520e2c55841238e06061439981230d5e1ad419c844b06e6188a03cc49900f105269b28d14825f0db422541238246177495c41238bba1352088c4f50582449a067c4250762178a04dc09b068207c498f83ea81372e3c19e8afd263e1aa2048c3e7157101e625589b107ce26ba015c19d00f2024401580090136033c4cd81111b9a2ab45ca80d323a20f943d08b9310a650d47c98b9682230674048809b133612541058aac819f01e40ce890b0122026c556819d00f2024404d899b0f4e4b9c5c9409b805602440ce809b019e2ad40048499067a20941898b00819f0cf44ba409b80f223cc015809100f2067424a809b067a2a3a04dc4ab134e1e9c19e92e715fd00ae048809b155a0674015819d0122026c105899a81374d7c0488079033a001c24a84ab0136033c1058a9d158621e41898ac509e219a456040cf800e26144da80bb1ed5026e0488079033a208461489a701360cec553409b8f4e0cec5b3409180f206740488dcd01a6033c04d884f01ba23cc5d294350925033e0ce809100f2373406980cf001223cc42780dd02220cf45858a9307ca50d45834111867a25e206ed4150f0e200c236841c819f4d7c04840bb8626527a048c091033a001c24a84ab1ed6200c3c394151f462a6a048c19d13523dac4018787000e50544c14079812201e45c1409180f202441a0833d1605024603c834106764c7c5b54079833a01e45c784ad012205bca0a409181222e3a04dd35f00110246256800713023e8c54c407990fa067401580071ed6200c3c38341282a262c9428a9e80574d7c24a40178e3221643d180ce800f0b0c05d81490056073c84f81c5028e1a1442b846324da001c2618079002e21dc2ca87990ebe463c3a685cf09e61abc2f485ac80f3073c0a382850d46068c20b80e102463db2015c079000e283c0a480170222026c06e8499012201e40038a0900562722088c091000e0dc2048c1fd00f30cfc0a480170122073c07080dd053e427c0e281470d0a118c0038253022221dc3cc834d00f223145c7407989861d34073807882470a7c0a3868508c6457a088d3fd082e0adc8b984fe8137066404d4091867e0242070c0a323cd02460a48017021a1264070809b012204440918017056a200c468913482230a145c640e1802e0374086402b805636ac85c4091867e05240708285069a02445c740e182221264070814c824742e45c240e1898605243fe874f27fa1a2c19a84a5022203840a3844b089243bc245842706ce0b84097904a822303840a4801701360cfc0c7409b9f9a051c15a918702d623ec239931703061b1434681190136048c08885fb022e00b414985a91fa9063e0a486a3069a0d140488b4e81c3052400b84c3031e038406e833f03fd037614f82b503da44948c39481005a037412088ee83ff12640a6c14d068a42e45a240e1853e051c34587fd27fa4a241718fb708c61d3c15c82b7038a17a42da85eb01c1063e0cc833f002e052435184c30ea2051c0c78fb70896037c6d1418f8d1a19e41a68345169e12e433d414d90063dcc19f834516922d347c48aa08293063c0a4814d049e001c0ff821a829b093c003818f0436093c003818f09320cec4f8919b141e053485c8a08829b200440687fb0eda2824503814d00562722127c1fd031f0cfc1a68149031e2e3c2d0810c831f0cfc10f833f031e2e0a0ffc7330cfe482c2ed84771b721cba0c7c14917e212bc194814903fe2e2c24c88030f0e063c09b88050ece20043fd84af066a2e241a28b85084620dc5a0916f2202053432b869b0dca295a0ffd19b021905be3c38803065105260a4816f000e) (ReplayFast.packedGroup 6 0x48c20fdc73d1b9507de00d83d5065507d628e909683e3128c3a084dc83a71c14383811683a307c40e881a1133107460e981f50b2a16242c781f1103e15f40e881fb03420ac4982899083a707c40e941f58b1207c40e881a112e507c607c858903a2163c2ca82b10e763b320e9c595034225920e8c73b226e21ec8d541cf80ee0e5a0e4c00315e9071e0018bd0838b148c115859a8333000c4f141938006213c5da418f800628720c5c00317a505d6001848082df000c59841678a3a42da0b1c003034212020b0c78111b1057630180f323ad056e39281730ee505560aa89e90cbe27b20aac6610c7503be40586570ffe3b947a6407b80f603bc79883a91e1903be1d68dc081bb000c5ce8b210cc62e4206dcd371d3e04046bb40d181a229ec3308a4481a3197c3318a48804312dc484802108d102ee46f8a2281373b0c3718ea08013000c5c340078316000e05d834101b6001c068823b0136000c0ae80ef001207c205dc0bb0676036c00380d10476026c001815d01ba03be19987ed112e058c9528361273d036e06d80ef068e0584068931f02aa056a0b0c3411621056e06d89e682ab0cfc06d8b1c81df002459c80db813603bc06d834706822d020a9c34113f5036e06d8f6b101a1db400480bb11922d8a077c0d109864c8206cc23b0eae114c06c40dd80122d8a06cc29d04761d5c0a481f703ea123413740d181b203441a08aea81b7026c0a940d980122bf4068c34b067a02ee0048b8e810b0cf45c540098012034400392f502b90136199804d01d20ad487191870391002604280d10176002419f92f513cd021605d808513ca034497a8008810b026c0c9808481a3026c10380bb81764b9c0ae80d100124bd406c833d15ed036606d800925ea026c45f84ab01b24fca06dc00901760d5c97a833d15f503460ae809b001222fc06d80bb09324bd42558b891332102c57584c910061e6c0688343168103460048357098603440b1944b1dd1036e00480bb06ae2e3206cc497081611d426440bb8136036c042800901762e2c0ad84950932055425290b9101a1db4464833d069e0b0c1888b6115f229c414c80d881b7056c24a80bb093242e44018787282a2f2a05dc00901ba055405d815d01b64bd41ac40d984761eec19b8185287e03643ab80ef02c1037605d815d02aa002406e92f515d50586433872106b6503a06ec0090686036c5a040bb8136054c7b580bb01b9057604d808481bb03745c1415b800600220aac15d02aa026c0048003092a21e40ad833f25ea283a0aec15b02aa026c0048003092a21e4185415b813605540048003092a21e45c5415580122f745c6809b0932000c24a8313293e42e20a9c8bf001105362a7830082930a747cd4141863a0bfa068c4c101a2518c3a8409b801205248bd8141043e026a0a4c09b0262050619f809b833a27ec004809b22f6050204dc19d13f6067404d4141833a086a091c2b5279904461a2833f1695037e216869481b70cdc25285110dba0cdc11f40a38906028a06cc18711b902960c28920814711ec0a9409186ba399a02dce891e1a416c7154059808206943a991088013028c02c805b01b60244973800880b70244051800900b2016c17e810c81230164051821e80b712bc24c809080b3028c06f400980b20024051805b01ce04c44fd40a38012130c0d1833f00120164073809a80f3057415d405b955627ec25789990b7a473a02cc0090986068c03c80a300b6036402c84190a06029406dc4af0932001c7078f7317162c748d38b8c81b3016c10f80de814b17c484e80d90e721a642c191e30c71016e19f805980b2002413089de80b3028c03c82a300b217cc20d91d7065e090c20c80d9213a016c05286750255016e8eb83fb01020c1c84e80d9209641cc80380db0ee60dcc223405981460a8c03c8059014a107c09585f501b242742f5867480b3028c1518079098610641b185f507f6036484e855b200e020402d928f07aa0ec433a874b00b21b02051c1230222028c098c34915d504be06c82d32071048e0518b890246044405180071556126425784c7100a1d9c4018f7304be2c745c6812f17160d145a0904b0b7e1a6c52b8565062a1ba2097c1c70219048e08880a3043d033e36b80ce8223028c06fc00913f502d625284488147028c19f80090135028e03c833f000e00244f3821b01461f443e58f6b08e2282406f8404814705541b885bf139101e603c8499001227ec2578091898e200c3c38007014501e619f80090122086c03c8f6b140e0024a0a884f01ba1e1c50887cd1192283c3138733237e27d2051c4cb01432e0c09c8b1c81370cf44ef4091800e279a03cc803101a1e1c3b69415119227cc0aa833d069e272c4f0831302ce285a02cc0a3055204aa015c14b030e3fa2004c09b0142211434d85f1286a4b9c0ce802b000e033419c8499016a03d4004819700f2100c02c89170aba0244088883f093a0c245a04111a93226ba048c4c3101e26c202cd2e7108a065c07880eb060e50d402c81750a0e0a2c15d82bf259a1b547f3838b10ae140202cd2e7108a03d40cb80f101d60c1c2f8943509821c0c0c2809105764cd428387bf07ee0164243804681234b340888fe7002a522a03cc0070056067404d80a1016a4b9ca1a80f5001201e424c80cd1b2611c426688030f0e3dcc8d386f680f3)) (q (ReplayFast.packedGroup 6 0x5e413580ca82f3036c9f5800704a612cc297805706fa000491682d701b604cc6d880050ab6020401684290922169c08b8fbd05263fb418f88c28267000429780570a2e48b416b8da3032e0c6c0bc826906fa12cc0998183050a0fa40154285a45a0c6c0c184b307d21102099c0010a5e015c28b922d05ae368c00281ed032e09a41be819f010204ca134c00703e505e6000852f00ae48b418d80051b46001c28b82d701b607b40cb828907664a44167818302f206740958389002d05e6916808104a60df40cf813387120fbc1f4813302f1065e1d981658c7a0aa409fcebb05c6059206dd1290002015c916813f05a614bc18d81830002015c916813f000e020428b819701b641dc212843b085205e417c86fb01cf03bc4d740db80ae020406d80e71f6104fe00384a104a6039c02b80070942094c0408fb101b701e443540078002015c9168da3076614bc18d82d701f20b8468a8db1000e036c83a9076800f001c04080570a5e36c4000922d0ab60c6c6d183b301f20b5c1708d15027e3ec403c8485084e10f408b83f303064bcc13482f2827f48b4146869f01b6060c09f80f281b7065c83b84a10345001e29780571b620004916831b1b460ecc00282d705c2036c68a80f90732080c28b8fed23ce001c1be84b309ba0a1414694a9028e1a7c2244285832e368416180011f62080417282f3050a1d7c1f9873105aa1d240778607099a0c646ce881b09be365a17bc1011a790b8602b82e101f23d0a171cebb0c1a183c76a42e180ae48b416b852f0636368c1d985ba85a710f483b40eb81d62af215bcd41056e347c6b042cd837e11947cc8d3880f701ec1e881be853f06fc2cf807a82c30584251829e85830ee491942b781fe03f468b4185879e06140df42a39a7206fa14bc163053d06fe0df8b7a851f1c8c16f41bf837e0cfc50141a98e260e440d4404da67e01320dfc19f037d098623c887084bf12c44764125824a260a060c0c11569093e18e822102fe0bea104c37914660dda0dbc209036e092c3d488230b6d090e07a943e80d31d0c0344233867e24e20b7cb3302de2fcc3328be281b305ac36282bd20360362105cfdb03e705d412941c78006068a0e0cde70c1e37a20c2d4df05820b4c6a6413997ea2fb45bb40d181a204e4542416f8cc2198c5f241659d9e182c7684161894605d209cc70901a229e43328a4682070aa453985b3145503c6150909a81d703044d940dd9fbe4b3a02ac0551141034e2a09084819f03045554055921a015438940a589421f8a047c2b70b96182c3068f5c810715ec337405389b64e2a010c1f310ce0d6a001c19f0005007659a830516c1000e6e6808f03020084001819d0106097c14780530486373414d801d02ca12ec052824f027237ba047c165011e060a052d01b22aa0c842258fe707c60fcc3a593bc811f000c029819d053603ac07883070106090c06e82cd049d020e010935f00fb0d0419e81c080a7001c0ce825280430594856843704c2002200ec16509ca007442f8479091202946e6401d9b9a0594075801d052e0b9a00ec16509ca141c2168d3301a6000c0ce819f0536020c0c08e4d234a0c74192831b0012149c2978f4304ea094c1a787cf0f0a040c19d88da800706749af807d00060ac40b0819f04161fdc00481c9260a0942001c16526be067c119800702c200740c2890911e601f4001805305ce0082029c425019d008603e819f02ca4d7c0ce8233000e058400e8421037e008402982e3001205bc182825080a708cc0cf828b02ca1bc48de851880434d7c479819f046601f40b2819d000e058400e81bf00060a2c008809d011e060c03d80530b161bc411782af066e008200ec635015216543ed912900390586119819f00fa05949af92770d7e50940b688f901d603c41f182a309ca02740df844f00f6097475a8409038d01f60cf8233000e05949af82e124ee1afc03e9425123605b447c80eb01e20f8c39f859105460584272809d00f509869af826085e302ac9a8839307f100760c1801d011e08d4695820a85cf1d64173837685c73b7c77483a71de10b869af819f04c20022119c19f033a4d7c479888504bd082e105833b04650b7625981f085a70e846aa42c1875a175215fc4a30b8d0aee37c80e50dfd0ae60dc940906ed09361a4824c856f3d947af860f1e89071e0e3819f141a207c1a68bda85532e240e3819f067e2832151c6bd288600b20aaced905ee3b4a074c0e921c502ee0aa80ba8537002414f829b03150a7e003825285370c4c0b74297884a10320ffc3332591064e3338907091905860ff819302c10a561e1804b06f509de2ad82768007000c434428f80060e0a145c003168d09860018ade84bf000c4ce4253800626aa128c00316bd093e0018b90849b000c4fe424380062c8211fc003156d08ce0018a4e8417000c52d420780062bb20ffc003177907060018b04837f000c5d5416180062caa085c1611eed03161fa85ed2715013e02787e1224a03ca027d45b009e0a6406281ed037e09c484b851d013a08ca06cc5d30ca9013e3f0804f04ce0a640f6822f019302c40859446818b17d4a2d404f8fc202c414c945b047607fc06c826f0382013c22980c9018a235206cc5c3193603620ffc29928b61f840f6823b01ce02c4a0981591e86511c1ad81bf212e147411941fda826) (ReplayFast.packedGroup 6 0x3b8c6fa8f251e420b243718b348107034c3128173010509462cf800d1f3107868b4807a833b067460640a38146204a0efc1a103020b7c53392e4839b05ac90190e30342299c9cf417582ea256419f8998831f24bc1794175833e094a03ec07d04a1046632c938e81f33aac7618309048a0f8c75a408b811601ea03ec07d0011034e0c7800d216d025612b82a880870b7c4659156801b010c766811901f2010c29185210a3e16342c5820302c608b4111800d1a963c6c7458e5f006a17843d287d31bfe025478e80d31e0e0f8c1f0907302ea3c62069c4eb09de40d4819832c801b0034290832f0a3e148c29083e307c2073401b8f5507c6147c2918ddb1d36034c73887b31fd617847ac41cd9a420cc469a41758a82034c8838da48233010c77c40f980860734760822d0a42010c2c681c8808705d426d804280c33f1c52f4043857e05d428f851d0646073429185210b0e162c28480f900863ccc0b1887e808714242c585870a3e14742908523039a0afc0ba80f90646077c021822d115e01843f78ebc80c3010c11681190b89010e0b1851f0a42073479b85231cce14241018ee903be162c2c3851d057e05d407c83230fde0b7c93082230086351c0bd80610679077e124851f0a42148c0e68e6708623ba47848f37058e077a07cc32301f23c24021c2a91cce080c124923f0f5a1f7c3d488230f4a3ba479b82c700863ccc67481a506d60a6c5ee8b350b62196c930833305c61cb4111829916c23a440f08af885371b7c32f8f390b721c942d18f3481f303e473380cd03e6364c1258f3282eb0d1c0ba81cd0b160a6c774434782ea161c2c68420857f0afc0e6851d0b0e162c3a784db1e650afe1a384db0b16161c3a483470a46073473382bf034203341a18d92868f161c2c5874e8687092c0f9433d806a44bc2f043319a8a356c6ae8d4b1a5a034c0218600865f355c28d81ff83fe3ca2196c06f24350186030805f1c2d0cae7848d5103fe3c7a185c30b1d5d0ca63a48ecc86471cdc86641cd839a161c15441cd82c607320f9c23f155507360e6858d0a46147c2c5855f04ae26640f989a7135e3edc44a898283e726bc32f9145109a1d9c375831313060e3416f41cd8b1a095c0f9858d04ae06844cc851d0a3e26c4866873703990c86885828311150676674819d19ed0c7626d807a862b1d04a1b4311831200b2177c3c905de061214bc4b11f4e138c01d41398272217212ecf4f033a3cea0e3c1c71fbe07220e3c4a1038d072678b8f3b049a355a0b0c297034205820c7c61b0b3d058623c816b08ee0a5c23486bf09420b9c0b082b508f6135c0c7807b0dea09740e4829f250e455c157425d852e12840b584d705ce063c121ceab1d6a093469d41c98c3a4b940d1c25d251d063e14b84d902d611e423b8467056a4b9423f847d031e0274766909104ee15d4939418fa4a63b3207ac6bf126d01f60c781a3289e03d403e418f831e068e0b180090392090c0d1430d830a136c6ab8f29047a3d3a185cd3b03fe3aaa184cec31d5607d475740b58a4e172405a87f2860b021ca6342fd858a380a011c09f00461dd217cc071030906b66e88dc904023752091c1ad0ba63eb41998122818f090411d80c6827304e417c869d16f10bee130803a847f08fc0cf833f13ad0be6350813885e71bfc37e82e10c810b8e97f94d083930cf40e442e18c921a4216bc6570e26034216ac189030e1dd2169c33710ce4a5a167c269032e259a160c04b04110ac602581e906ed0a567928f37035e3c4a0f4c4a103d10a361cc856a85170e642b7428587323802135c399070906fe2b081be84d3159c0df4267875606fa12bc409037d09361d481be848b0e9c0df423d874a06fa103c3a3037d08061d081be83ff0e7c0df41f5873a06fa0d7c39b037d06761d681be833315a40df41978ac606fa0aec52303fd037e009815c8047008c06f40a3891e028a0c5c54d0581034e03380d282f3185c0fa41338a420a52095c16114a90386161879281b7074c40840cb83a61d72040c8eb0006068c8db8081040e06741264081833a066200bc163056100361458252800f1ac4483400580ae14bc040922d05ae368c18d83b301b6005c7d88007025636c40028079035d001600b8fb11fda0ad429780571b62003406d8001245a368c1d9831b05ae001c09580050102145c03c80e1034200b4100824506621d7c36780ef0315003602b922d1b460ecc16b80db0a5e156c18d80070256005c7d8811700ae14bc6d8800d1fda08f4914400d8a5e015c6d884270002095c2a982670c8a0bcc86d8862800f005c7d880db000e015c9168da307660b5c2ad80810a2e14bc12984b3019636c407383fd0b4e045c15e83d502f20804006813282f30af429780571b6248a4099c25903b1039e31e813f1359032e0038253096614bc02b837d000248b46d180171f62036c002855b0102145c6d880cb0b5616a48ef8087085200b47ea80e70aa60332073d30901cd032e08b84272105005e06d80070002015c9168da307660014297831b05ae07b40998db10196169400b825306fa12cc38f40178a5e015c6d8819d0256493c13580e1028e17444138016819714bc02b922d05ae368c1d980db0266001418d80cb0256493c135838907660c6c095819d1b6207b400b91e68197015c6d183b3000e04cc28b82530966))) (q (q (ReplayFast.packedGroup 6 0x220e3d273001106fe1be8008835712c400441a3896600220d0c4a10011067e39e8008833312d400441958e6e00220c3c745001105f60cf800882ef105400441738e7600220b7c4dd0011058626d8008829b1364004414989ae002209ec4d3001104be251800881b30364004411f80120e240ea40f5881e002206ec1f51e51036626d829a81a302540ba40c19c664dc205bc5e70011028e18680088123183476d400d8b3e00342cb408b8236147c37c40899a76081c757407da00a004485740539c9e3a841028e78808f0c247e28eb48013002419d807c8077149c3f9402b885a00ea010c5850c4a186c0b980ca803f05ac10581a1008e0774001841507024a2c26b8021007a053400f802b00a60ca400b82e705360604110809d0bb20c042e982c90a363d3c0fa825280a70abc194402b882a135c94584b7113200ac19b916d1f56219c3248906805700f408f82af06120f6464d88130f5e13346bd401f82d6082c00184150042053401e84d703424a2c0ee80470056226400f811f01da014c15991b503da233c4e285c101460a8a029c0030416007c26b8047082a0684945802b113205ac010814d007a0c241ec8fc51936204c18f88fb205245b200fc02b0416000c20a8021007a135c0d0928b02d6077425b804d066e007c7d584690d8a219a015c16b0416000c20a8021029a068494580470056047c2e780ed00a60acc6c18ed9099a3b4c0cc810280a7233c173829a805700f4026804f0006082c023841503424a2c010816b029a174c7ac80d102de09a47a740218416000c20a81a1251605ac0ee844f0d7e512437c851f08c2166a001c16b004250cc044820b096e05ac00186bf08d2122c24481412392008427280f511720b74003844f0022077402381a10056014c3b788cd2062068a029c6fb00f60874029408982d6000c35f8141041600840088013027a0732029c6fb011651f40ca402b82d6082c010800309ca03d445c844f034200ac03d824304460aca015c16b0416000c07a88b905ba008402381a1013a01240d582b30b9e05d43f880950121000e010802f002205ac10581dd008e0684015809d0302012c0248045016e030404480d90e92000c30382b505be073432b83330b8205f480f85f52136014c13b80dc81df03f40ba40dd82ea07cc06e80ef1ade399c07e8da881df039c10981bf0332362c77483691dbd039e6cb83431e8d03769538a7281b30b943a180d9066e4a5c169892905d9036615980e70e220afa001c02b0042027404480c1016e0114024804b005e0044023820b0342000c25b816b01b203743a4408982d61b2c044904b0bbd03762e980dd01de09c430c848d0722014a077c6210c5a014c298937b11c503762e982e50672039c310862d055611cc06e40e79d423b24727810f1d850376298863d022e14d4123908e818302dc010802b008a01240b5814d0c66189406940b7804200ac025820b008a01240c0809d008e068400184b702d6137412f82fb08f6128c0b086cd016205342ce851d016e03049c2888b0c3a034e13882be818317d40a480c0816f20ec2fa81a30c7d02c602e883b05e617d4320827724e501762e98f5902ee0342015c0210416068425b816b0056137427281c6805700840b5805d0055021668a80e680bb05ac02380d3029a18cc06e82428057139403d4021841605ac0c38261004245341c986bf27164c3c06982f88043061c01082b5005648348cd820b04c205ac0a6874900ba0cd40c081cc805700840b5802b0416061c216802d04c210ac23c80471172020c02e818103be07347bc824f0282116c184405d856a082c130804702d6061418e845b02820ae2015c20b0042079c15a818704c2011c0d0816b015606ac0c1875900f6034c02e805308b60502010c20b030e098402381a1010a1d043a1802101560ddc14f402182d6082c0c38261010a1d043a1814d08f2011c2448487096e00ac216802d085606840c180ef016202dc1bb812f066e07ec1398021093507ee19b9253044e0c0413a86cd10cd04be07982af01f103be10582610e861cdc3a08487008e12dc0b5930f07fa116c8da8301028204bc9db9123101102160c38479008e122424384b70056082c130842b034205ac042881f02da113c35f87450306494c05590b5236a1bec6e786971fc203e49474085830e10b4016820b04c210ac24380470342000c0b5808501a6053475f8633251e1df404193850485021602385d3030e11e42448487096e00ac0d0837700f602ac04287ef052a116c0778778810b082c03d80470ba606840b5808503f61b2c044809501de299c7338f37075e2cd2042c20b008e09840b58749010a116c9c5930f0c4203e2042c5d3236a03bc0428af8830f05ac45e832305c606240c3802c8647082c25b816b08d21afc023800309ba058425b84dd0946174c1198f5885e7174c7ac87ef012a3cea060c5d31e2e3d646cc8e0b0fde10cc06041c7838e01ea171c20b096e05ac23486bf007622f402384d9007a204c1bb83d5005a05c40c0831d04a202963198242808f082c0b58079084a22f401e8047005a06241ea80a4808f082c250816b084a0514023818285930f64409922d138906860d0820a857f393c76283431af5082e001820a829b167c006814c8537355c28d82671e9d0536128814d0b2d08ce11980ba84a7) (ReplayFast.packedGroup 6 0x154024817d02c6001401d81ab08d61194796817f04c210ac3a4812b02ce4e3c419805722721c9c17740578232059a02ac049004200140d581d500aa11ac232817f08561a3c16f80850b3e06e402b4085835611942158f2d118d01560ea854b04a21664019c0a900660f22024c021000a00ec0d580690092067c0b7826108f6119437a877308c61792024c0690042000c00281ab009201542a586f507ea16740bf82df0066015e114830a80ab06ac2328f2d04c2186c9c6404980d200ec0d5857907ea074c0bf83c900661194796848b04c210ac182861b022e118c2d640338dea5362010c003000a050c0d5818102f60a7c235854b07ea067c49a82c080070014001816b1a660a7c2358479090e122c0108181028624d2010c1e702d63f340d593f5240651043ba80210b31001601d8019006601a40cf80050c36012402a81cd00ae19e404281df0546152c0b5943c810b148421281a10356153441c405780aa0734002803300d2012400c8633034210940d581630522184c0ef92431936443483b80511a2a05d202ac005006601a4024817b028a44341514049835601740ee817b028e212480d4005800a01740c0807a800b0124295800502fe08e2002c0490a56110c2128127006606840d5818302d2057c0b580550002369c02b818903d212441c783d7022e19e400281d680ab10940938049088614ac019803b00aa19e40dd83910a6620c202ac4250092110c0c181ab02d600cc093823509c634ac00c819f034205f40b1861308b201541b78051033a41dc15b80c3139d015622181a1003200cc03484250c3e07a2024c1cd02f60122002c23503b20a940024049839a077421281ab0dae217c183803d03ee0152019c425035600cc0c08145009200f406281e100f6015436b81f7060d012641580338032109401d81cd052a14ac019836f009244340ef82a30a9605ac46b815b2879012621280330712049a019c425052a073400c81ab02c6068401d801f007a031415381e91b46049c0ce8051010e41dc3c083e9035200cc3a4904b1282021201dc0bb01d601240b1818f0076059c0688fd91715059e062800d090e07e201dc18f032603ac024817d02c606ac1c4803b02f2407436b846708ca14740b385cd02fe152c0978337036243440b7912913fe09b465b8ff281770cfc05d4179871200ec0934167823a14740bc800d0b92169c9c741279a6605fc0c240c5835600341288828817702ec13080c48177063c0c980eb018a121c01d8fcf017605fc22e807b02ce4e3205dc18f032600ec7e7848701d601240b181ab058201ec0c080bb0022025c178403b8856121c0c7819301d601240d58389271e4074093817f007602a4169811e824f0e24a2a84bd09f10316062817d0356049c1c48ffb10be40740bf83c90a4e1dcc5094127846e1b5c0c7819301d601240d58fcf017605fc03d851d001a0e4416640bb9f9e05f406280eb0092058c0c182c1052e02ec0ea8a128177173c05d9333024e0b7a11bc18f032603ac024818102f6217c7e782c88327068421281cd105645020c7c0eb009206ac29281530342109400c86d70e22173c69885c90cda0ccc0a39237064e096a0a9c929207604bc0b740f982fa27ea075c0f9069a03aa07cc0eb01020cfc5c740eb810205f450980c582fa054a053c16302e901260b18175046e01243168629014e1bfc034817f0356195c0b1825f053e155c0c9808102fa16bc06280cf94220d345f040c581021c3c0758341019d029e034823703020124928824f00ba05fc316825f018a0b7c314817d023e08cc14b4049846e0604127805d02fe01a4024862504be0a7c37a8027077a0b7c00f80f9014e393a07ccb1d06762c52053cdeb1d41012611b8181049e0174053811f009103162928fac814f061c37f8525031d017621282948093007c0628c9b046e05fc0c080690092097c49786410bea418c2f884e9287a1b442e8865104b24dbc16f805c809308dc0bf8069035601243ea8525120e1a3a024cc9b029a031411b817f0356007c0cf83f500ee00f430c824f030201a414b80f910261b441ea84fd127e00b4999809d00924dd4053827481f303e446040c5846e05fc062864c852f3cdc7a582451e25031612791cb003e08dc0bf81ab0d76155c36380c4849f08dc0bf804b0a4e36c411cc31b054508de0b1824f046e007c8498239030a06747e781a1084a00640cf862d007a001414b8da31a5641dc68a845884731894314801911e908de12781ab28aa189430b83b50f7e05ba002c237000a08e211ac23504720a847d8424f80f6189412781c885a7147414342c980f60b060068251080d0afe7a48f3504023c8a15cceaf1d6a06bc755402b80563c2478282011e1900ae0158f1f03ea3cc2015c1af048a3c82004c02b001102c60588008852f0a5c00442b586420022158c31500110a9e1608008854721d4004429f85f60022091c123001107a60f4800885370ac40044295a192002213ac2d7001106a60d4800884c30984004420984120022034c0690011015602a800884e738dc004425f84be0022129c8a7001107460e8800883e307c4004424f91ce0022123c75b0011090e4558008844723a400442218a360022105c85b0011006600c800883f7244400441ed903e00220efc81900110776486800883ab0a9c00441cd8e26)) (q (ReplayFast.packedGroup 6 0xeec0048775015a010471782e91dc501060d3806f0a8e09ac3f2804105d23912020cdef1c52010409686e6808f001c0b080571d35008e0a488e48037001c0b080571d36001c0b0817f1c8a069c0038161008a0604001817f02c611440358023003e382c00d802702ee05d40fe82a9149a09a405f8d96804f05dc2cf820f0116038a011c06b034e001c022817f030211441dd83c500121dd4056801b1bde37d4702854704d640ac82d401b8082222200acef705d20bac7214007800e015c001817f02c615749c5801f29ba00547488ee906060154733401582fe000c02280570076001c2ae801f02c64e2ca6e801b288e008c0c0805d01a200547638d7b1c9e3b140298514802b01a40b1817f0aba000c9c5807701560054a6e801f02fa06ac319816f04be071c23e847f0dea4e1413f828f053a0ce40314023804602141228e951e8e3d247368d97040a1452003c057000605fc0b18007004e047c00f80d10047008c7744027800e015c001817f0302058c023844f004e0a7c12f8389041d009e37886f308d64a3401380d101420b7c1818b14808f1524001817f02ce0a1c04f83bd10be4a349f884ed053e11e4244872502121812011ce911e620c0c1068a4c800f00ec02b8045000605fc0c0817d02c606ac0118007089e061c14f80690c0e01741c485f50a660fcca6e85830a621a0c02d8657008e05d406a8afb15e2213c566402380d200ec0c0805d000605fc0b181ab00b2008c2fa85f10bda007ca2383f529ba034c310861d05563ebc05840598006058c00d80590c3a047a02dcdad1b7e366c6e88dd5008214ec10688a280b305fc0b18003003600ec02c861b023d016614f83bd0c85015e001817f0c22007c02b900f27e2000c0bf861101ea007a02bc18102fe000c3088171003e1dd405682d505ca011422880591c0e3bcc71f8041025a016c1dd846b1e461564036805680b7114401d8f510a260a143eb878f02ae01940368dd71e460ef402d405982fe000c308801f07120162050ce671bfa0b1477440959fba18343058f4680b709dc0b2405982fe000c308818102e2007c3ba82d505ca01140b1845108d634cc9bb855905ea121c244809500b601647718def00da14fc04ec12d012f404c135409584821eac12a829280b70a047104059815a0164032806d1fc6372202cc2e500ae37d429f826b0fca3ea402c93f91bbd016647f83c702c2382a02bc041025a055c3c88ffd0f161b9c3f384f709ce06941358e61043a3c92022c00302fe06042288edf1c5637cc096805700b2184400f805b1e0a01140368f1102ae14fc7fe87e704d5011602c8003201e011202dc17f000601643088389003d01660bf80031dbe015c0c08df31c5604b40be816308a23a2403581570f2a3ff43db87e700b601640228027077a4e1472e8279040a078a02cc451065a3c1202bce2b05ca0ba43088e88808b3714001816300ae0114110805900ee0e24055405982fe4c3a02bc1631b1e03bc1108f0880ab0814526401d819a04945998d7f1af2182c6c0401b8026006c05540038152058c0018097013a015401680950302082400e80570612025c04e800300aa00b4120816300ae3f1202ac17f00aa002200ec0a9003e1dc40018161012a02740c08209040605fc228801d044203747788e3b1c0a3c8490c8e94803b02a4001801d02c2025437e803d00b1025600181610cd5020e18c87c71fd648fc0da8de280b3052404b809d00aa0f64188881280ab05240bf818103560f6441a404983ea3d3a00ec0030152007c0be801d02ee05840bf82c10552065c7a7403382c23d3a00ec111141d000e0c080a9013a082400f8097040605fc0be81630066012400e8fcd000600b4056805480af0a6418b40559e123ba46fe8e39005604b402a8a0f16c20c0c0a88a6700b2399a02acf311fb231040cb8557287a0aa40cf8f3a803b01747748dfd0142015400e40498152029c04a806903020274104805d006600ec00f809702fe05f40b181ab00923f340018631005a00ac066818900ae03c41ea8771010606ec8cb83f3014a09146c78e891cba3c3c0db8f10814b039c73640859dbe09147784083844e14b4321868f029a192a02bc2df08c6089c31e83f3232d01262e982330091015618982ac80930a5c77a8e091c8208ac1128e6f1d320b141748b14806700cc040803b0152007c154824705421d92023c9e7140e27ec44889f0806702040d581f102fa033c0b180a9013a0604104805d0c0e03440ba803b003e025c0be837113f62e0c1a4884f25422bac58e8aab053206f43ec8231027e15547df813f0512011a010c1ab0342109400c81812486001493f82908007008400283750066000c2a6800d009218cc0e440498066000c2a680210b3a003400f803b009224f48b8823b1f610126001854d004216747e6801f0066058c02481c304c600341c98c9b005a0f5402b818323b2020c02a88128107097c470808280af326c0d5845d092201560a681c8809308bc7d881ef019a086445b403380061534010859d001a01a47e68005035608b4013809d012e326c01683d5030205fc16f86f50d1e24dc3254021804206049fa402180061534006801f004213a49fa852102f6029412f402180061534111800c800700849fa80210006001401d804900aa015c2a5943d04a24e04095803280af) (q (ReplayFast.packedGroup 6 0xb5464f800904ae0b3a012c1a1029a371c0aa401d800a00fc0bf81630006125408a818100ae3b0c766860f0c1a04f47628ec70a4e16942a890c70196121c05a4001807e100c002801d00e6000200ec00502c602ac03b830880033a84002803f08060f1c1c5809905aa000c0c0801d004a112c01680011f4e01d403286d303aa01ba032c6ff02e6019a016c05705510006012803f080600140d1800122161114294813f0c06019a000c001000605fc0c085c122de509c0eb813f09de0fa40aa814d0922024c2174025a20614b4168821d227a01d432480da803b001401f8403078e0e2c0018057005a00740128649102e1b6415481d500da46040aa40259c9e060416f8deb14850076012802d1c9e068c0bf8163007e100c002818105ca170400e9447019203341ea80b307fa0924329826f00ca37ac764809b0105019629282e0803b06040bf80250b82438c172802d1c9e001401f8403078e0e2c0d1800300ae35940448ec9003a07b437681f103f601948e28154803b058c01f84030302015c83481d50ba634c414a81fb04e241f400e810301c100960168e4f000a00fc20183c705aa05fc0c08fa722160b9417a80251aca03b43ba9163026a09840448ec90faa034a044c00501361e32012ce4f02c600fc002818100ae511c0ac80cd018e063406f82d9004a290c03282c51bd646040e0402d9c9e001401f8403078e0e2c04c817f02c6060402b87af00ea3e9c88582e502820bfc38e8325057a00b43be80ed019a09241378867010646046f5407582fe0c044238a4c807f3ad40b08ecc800b058c04a8075007e0014044403f80ea1144858818100ae05fc6f281151d6a152c128803b0dde071436d8203044a393c75094a5007e1e34758803f058a1e343d88e7c80eb0f1475a809100e900160b1840300ae0012048c1630806015c0488005878604cc2909249001200147cc849502fe0452048c163012202560018494812302241de80a91d563a8402b817f1c42045409690cf072a3b22044c4030572021600190b080eb06046f2407380f60f1c16a8099013e3ad4038c05704063a8476182170426156c72784450a523b1430782a880df1b5498592cd0ca23fbc0eb406d9d820244769406b932a095c5bb406981ea401a033c0c31391019602b89cd069a2a0a02dc49500ae04e40cb805a80770f142a5803b0b35018e12880390e5501762a6800c80b72d843528bde80b3240c07e80ff1a35015e111817d00ab015419f817d0435012679480491e2d015610f89fa8043240437f400982c6012c1088609215e368c1bc887703420ac42758681041600840e781810892215c37f8429030e03447338009166601547f080f304e5015604a82be80a714dc2b68e33020d002600488a8808f0acc29e8016808b24040d183d9010d010e79d8d57040e3ca2020cec3048a3aaa01dc4eb0236003201cc5490019007e6ab8f4f04ce3c5a00dcf1703fe355a00ac1a302dd004600880150036007c319822d0b3d007e0b08eb480370054008816302c200ac6d1804b06f214ac06981611e6e3ccc6c98e670496494c0cd8ee91fb207cc1638a7100862cd200ac01102c605d409e816101a200540158da30096034c310801b01fa06b4038811302fa0a847f9401b9b2208046cb401582c60344008816107fe18cc15c401182c6058400a81851b4642bc0098011003603443198088803705d40b08d931cce3ccc75a9407049618cc0f9859f02fa0a6407b4015865600546a481af1a9900561958207049a3c12007c06720dd00261d782fc8007058c0c0817f0006001c01382a308d634cc0048489091610ac00a801f001e006c3ba91291cc23a3422b8df50c224ddc01f82e502da0904087907f1e49003e0038181054e11440c0817f000e058c0018027054604cc00a801f001e37841e0803b1d2e386474a8e910a1601b429c860f007209ac3f4881d051a0c3c145400f803e05fc0b18003000e009c699842b0916122423582a302660024025818108a2245403a861126ee02ac01682e502da0904056907f05be010471d8e051cda01b4096800e808301046ef8e0904260b1c09040418a7200e47088e41007e043a01cc06d0139007e00a800702fe058c0018027054604cc0c08451003e3a146f78e291dc63bc4308812d00da14e41728096801f41440d2803f001d007e00a817f0006007c3088e848037001c0c082a6802b058c0018007004e05fc0c0801500363b8a013c04b00ee0edc055401b809606ac228801b015601cc03b81331ef238bc6fa8f21107a3c9200dc3b708ae38bc2b98df4802b001c025800302fe0604228837f00de151c1518133002a38a471d820d00360f04135803b1c721fa471e881d0a16183c145401b9c7638a41bf82a3003e06e47bc820105960b7c71c835f02c21bfa00ac00702fe0dfc15181330a8e01bc0c08451002a0e1c17481db0fce1fac7fe87b902ae42040968796802b001c0bf837f054600242a3806f034e000c0c084511bde04b400a826b0eea1fac0568755007200fc6c58e5907be3a8200ac1331de2080477481611df1001e001817f008a001c0b0801b008e010400a81f51c8a0ba40138ef0802b05fc02b801b008e0054003805305d2317c62e80231c5d014e0bf80570036011c00a8007196a32cc0118ee28083011c00d800702c201140bf818108a2) (ReplayFast.packedGroup 6 0x5f400089fb0002000c02a8703005a00140038013112a08fc4f38887009a0dc2002c003025e065405b81970009001e0008a10800b009c36d800382fa000c5078001867e0002001c001000605cc1e640038012002c0038005001a0f440018020801b00040058023000d00160038015000a162427281be800b00142728e270dfd002e0048001005a05fc0bd802500220014894800d001e055437f9071011e14ac71386970cb201447d7800a801f008c0074011802a0014894800f08fa003405d8527002e007400889ff0e32006c00f8265003203a43df83b501190096004800102fe003c1e8802383a20f3200fc01f014d007602b909680375164053401982c61c9a009d2a1014d004602b85ce8017015c0b182ae8013058400080f5000e05fc004800b0032036400d807f04f9002e0b080f5000e00f40a48d0300160364012801a8017068c0b1805702c203d46818007007a05246d1800b0026022c857802f0e321acc008801d07b60f4c1ee8ecd022e153c2bf804680230b9437c8011134a080c4e9400ba0e6008c37c400982c203d4003817f001605ec0a4802b0032368c43b800900520d0459c402b81ea001c01e801b1a063f1a005c16101ea001c04081ed00161c6400990af0035009e02b80631e9d004e00980a280470ecc0224021878e00aa00bc1a11b8d004602b82ba801b068c0f8400182fa27ec10f8001048604c2000c01101ea058c0ba8b8d093e00cc00680170896195c7bd88510f3e064405e81a1088e121c08280310022015c15492a11556008c5c5807b01521dd404f8a5708221594000401782fa27ec0868163001a00d40be89fb00220dbc1b6803100462e2c0108b8f033205d402b82a900f2009c52b8565000220544788603026100060b1805701e60f2c00080171d6e0bdc6be403581ea0042018c03500622d0201ac033001a008c0108b8f0332015c9c980271546507c2cc4033801a008c5c58b8d026e051c99c86611639009e0b1817d13f6015c1548175171a4a84555804f0261004602b82a900462e2c0108b8f0022094401c90428023065c0b1805701a20042006c16300462e2c0108b8f171a127c02b82a917064514428879f032202f401380d1032e0034008c0331e610036006806300ba0474008402782c605d45c6849f00462e2c5c1914510a21e7c0c880bd109e2c74995813700ae0aa49508aab00422e3c0cc802702ba00c45a082db272900c60be834513f5009e0b1817d13f6015c1548175171a4a845558b83109e2c74199802317164cac09b802722de0432013c16302ea2e3424f802317162e0c8a288510f3e064405e884f163a4cac09b805705524a84555903b116a058c02b8023207605d45c6849f17162e0c8a288510f3e064405e82a925422aac4278b1d066600845c7870314ae4a5c0e58fcb1f5a1ebc00b8f8520860b541418bfc804703e40108b8f03da0432010c17d069a27ea00fc01f00b2240c0808d20803f01646b140199fbe0082009c16102fe001a005c1730e52297c00340038006001c1dd83b7077a3c5c7a7850f0026155c0d180b703f604bc02b809f030202a40be8ef90016006436d86e31eb2054c98590691ea6048c081400b9df2340c7a78f3b00ee0834005807080333be400380a91c8a29c400c8e9b26ea07b403340198a760ba406090028027001c1de8f4f077602a477c86fd01723b34538820d00173a6c13b82b4800f00647a78019003e058c009800b00920f84003806920160c0437e872b00b63d6a00cc00b010a004c00f81630016001c24a802702ee09443778f59007608ac10180231c8a08842708018804f3d6c0138f2880470604005401f82c6015c0688f3a8027058c00580130302098414d401380160604201804b215e0de42958f590026494c01f40199ce204ec70540139c8a3a6c7a78e0b107a3be2005c00b001f010c0e4800f04ba355a007c07d00323f7a005ce45001e007c6ab8f4f00163d6c7a7823d1e52340c01e80451b46068c1f083e302523d647388f551bb614343238215002601a480d82e6802714dc7228e9b0f92014c873827b0f6a07943fa85d70d4d002e6ab823d1e52340c0b1803d07c6155c0118ddb1b46401c1cb83e11ce23a6c7aa80350a7609ec005400f801e0dfc00d911f1c8a05dc0b18013092a009c7ad82510a96039437789a50db63d640188e7124663b32018c2031aae3664018878d05d206ca009c2a309ca3afa007c00f0026058c6ab8f2907c6376c8238d9901f605d2007c1631c8a355c79483e31bb642bc78b8037001e401c8028e9b07c23d5413d85410017069c02f84952826366407d80af01ae002c3bf814f03d5003e722817700ba42bc36d83e31bb6153422881ab0082147c377859b1df23d6c234901b040610b42308e9b001e151416190010296382a020c17700ba3d640208f5b041e269410181b31aae3c5c01b817700ba1b6c1748ecd0f1a062c738404182ee2d9402e402788aa3912012c54d00c10076325852b0922021c1a9400180ae080c00b80008013068408540058346094a000c00501520002002c03f08060014020800900ae058c0018ec304023abc805900702fe1ebc423830100d500060be803f02c6015c00e8001013e034200ec0570552058c013804b007e100c0028025003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31501 : (runProg 6 (evenMask 217) (s31501,get4 s31501 0) p31501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h44 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,(R Z5267 u96 96),Z988,Z988⟩,⟨(R u103 Z2029 103),(R Z5984 u24 24),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),Z7268,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z130 65),Z4231,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z5413,Z1180,Z1180⟩,⟨(R u109 Z2318 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2986,(R (R Z7577 u24 24) u64 64),Z2986,Z2986⟩⟩,⟨⟨Z366,(R Z4530 u96 96),Z366,Z366⟩,⟨(R (R Z1411 u92 92) u95 95),Z5569,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u113 Z2517 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7731 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4827 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1787 u39 39),(R Z5716 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2664,(R Z6978 u24 24),Z2664,Z2664⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,Z5309,Z1021,Z1021⟩,⟨(R Z2082 u102 102),(R Z6056 u24 24),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2875,(R (R (R Z7336 u24 24) u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z183,Z4299,Z183,Z183⟩,⟨Z1234,(R Z5443 u96 96),Z1234,Z1234⟩,⟨(R u109 Z2356 109),(R Z6472 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3009,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z395,(R (R Z4599 u38 38) u102 102),Z395,Z395⟩,⟨(R u93 Z1487 93),(R Z5603 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R Z7776 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4857 u96 96),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1824,(R Z5747 u96 96),Z1824,Z1824⟩,⟨Z2680,Z7060,Z2680,Z2680⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z5342,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2180,Z6146,Z2180,Z2180⟩,⟨Z2891,(R (R Z7380 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z261 14),Z4399,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1304,Z5490,Z1304,Z1304⟩,⟨(R u109 Z2424 109),(R (R Z6532 u64 64) u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3037,(R (R Z7666 u24 24) u64 64),Z3037,Z3037⟩⟩,⟨⟨Z495,Z4651,Z495,Z495⟩,⟨(R u31 (R u29 Z1557 29) 31),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u49 Z2588 49),(R Z6831 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3302,(R Z7811 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z922,Z5194,Z922,Z922⟩,⟨Z1857,Z5785,Z1857,Z1857⟩,⟨Z2771,(R Z7125 u92 92),Z2771,Z2771⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4014 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,(R Z5371 u96 96),Z1134,Z1134⟩,⟨Z2232,Z6272,Z2232,Z2232⟩,⟨Z2959,(R (R Z7532 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z332,Z4488,Z332,Z332⟩,⟨Z1358,Z5528,Z1358,Z1358⟩,⟨(R u49 Z2492 49),Z6584,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3061,(R (R Z7696 u64 64) u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z543 76),(R Z4788 u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1712,(R (R Z5677 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2638,(R Z6890 u92 92),Z2638,Z2638⟩,⟨Z3327,(R Z7841 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z954,Z5228,Z954,Z954⟩,⟨(R u103 Z2009 103),(R (R Z5816 u38 38) u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2812 u39 39),(R (R Z7220 u44 44) u108 108),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z993,(R (R Z5279 u38 38) u102 102),Z993,Z993⟩,⟨Z2049,Z5996,Z2049,Z2049⟩,⟨Z2841,(R (R Z7275 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z160,Z4250,Z160,Z160⟩,⟨Z1187,Z5418,Z1187,Z1187⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2990,(R (R Z7590 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4547 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1417,Z5583,Z1417,Z1417⟩,⟨Z2522,Z6660,Z2522,Z2522⟩,⟨Z3158,(R (R Z7741 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4836,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1796 103),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2668,(R Z6984 u92 92),Z2668,Z2668⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z5316 u96 96),Z1028,Z1028⟩,⟨(R u109 Z2116 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2879,(R (R (R Z7346 u44 44) u92 92) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z187 76),Z4312,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1246,Z5449,Z1246,Z1246⟩,⟨Z2382,(R Z6488 u24 24),Z2382,Z2382⟩,⟨Z3022,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3022,Z3022⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z4604 u38 38) u102 102),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1495 93),(R (R Z5608 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),(R Z6794 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3258,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4870 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z5752 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5350,Z1095,Z1095⟩,⟨(R Z2185 u108 108),Z6180,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4432,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1323,Z5507,Z1323,Z1323⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6542 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3043,(R (R (R Z7670 u24 24) u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z505,Z4680,Z505,Z505⟩,⟨(R u31 (R u29 Z1567 29) 31),(R Z5659 u96 96),(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2602 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3312 u96 96),(R (R Z7819 u44 44) u108 108),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z926,(R (R Z5199 u38 38) u102 102),Z926,Z926⟩,⟨(R Z1866 u108 108),(R (R Z5798 u38 38) u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2781 u102 102),(R (R Z7138 u44 44) u108 108),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,Z5381,Z1139,Z1139⟩,⟨(R Z2238 u108 108),Z6352,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2969,Z7540,Z2969,Z2969⟩⟩,⟨⟨Z340,Z4498,Z340,Z340⟩,⟨Z1368,(R Z5532 u96 96),Z1368,Z1368⟩,⟨(R u49 Z2505 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7705 u44 44) u92 92) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4798,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1736,Z5691,Z1736,Z1736⟩,⟨Z2648,Z6924,Z2648,Z2648⟩,Z3335⟩,⟨⟨Z960,Z5240,Z960,Z960⟩,⟨(R u103 Z2015 103),Z5850,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2817,(R Z7233 u24 24),Z2817,Z2817⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R (R Z5283 u38 38) u102 102),Z1003,Z1003⟩,⟨(R u103 Z2062 103),Z6006,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7313 u44 44) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z4266,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1196 u95 95),Z5427,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z6450 u24 24) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2994,(R (R Z7605 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4556 u38 38) u102 102),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1424,(R Z5587 u96 96),Z1424,Z1424⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3195,(R (R Z7750 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4840 u38 38) u102 102),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u103 Z1808 103),(R Z5733 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2672,(R (R Z7002 u44 44) u108 108),Z2672,Z2672⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u92 92),Z5328,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨Z2883,Z7364,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4336 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1252 u96 96),(R (R Z5464 u38 38) u102 102),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R u109 Z2409 109),(R Z6504 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3028,(R Z7657 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4611 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u93 Z1499 93) u95 95),(R (R Z5620 u38 38) u102 102),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨Z2574,Z6809,Z2574,Z2574⟩,⟨(R Z3263 u95 95),(R (R Z7797 u44 44) u108 108),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z883,(R (R Z4874 u38 38) u102 102),Z883,Z883⟩,⟨(R Z1843 u44 44),(R (R Z5759 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2736,(R Z7109 u24 24),Z2736,Z2736⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5359,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R Z7506 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4447,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1342,Z5518,Z1342,Z1342⟩,⟨(R u80 Z2470 80),Z6556,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3047,(R Z7674 u24 24),Z3047,Z3047⟩⟩,⟨⟨Z529,Z4724,Z529,Z529⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5663 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3316 u96 96),(R (R Z7823 u44 44) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z930,Z5206,Z930,Z930⟩,⟨(R Z1870 u108 108),(R (R Z5807 u38 38) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2785 u102 102),(R (R Z7145 u44 44) u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4192,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,(R (R Z5387 u38 38) u102 102),Z1144,Z1144⟩,⟨(R u45 Z2297 45),(R Z6398 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u103 Z344 103),Z4506,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1384 u25 25),(R (R Z5552 u38 38) u102 102),(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u113 Z2509 113),Z6616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3083,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z554,(R Z4815 u96 96),Z554,Z554⟩,⟨Z1754,Z5698,Z1754,Z1754⟩,⟨Z2652,(R Z6959 u24 24),Z2652,Z2652⟩,Z3351⟩,⟨⟨Z969,(R (R Z5249 u38 38) u102 102),Z969,Z969⟩,⟨(R u103 Z2021 103),Z5868,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2821 103),Z7248,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u24 24),Z5296,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z2066 103),Z6024,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2868,(R (R Z7325 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4278 u38 38) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1228,(R Z5432 u96 96),Z1228,Z1228⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6464 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2998,(R (R Z7615 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z390 80),Z4588,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1437 u12 12),Z5596,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2531 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3205,(R Z7765 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1818,(R Z5737 u96 96),Z1818,Z1818⟩,⟨Z2676,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2676,Z2676⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u92 92),Z5338,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2159 u44 44),(R Z6126 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2887,(R (R Z7370 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z233 65),(R Z4380 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z5478 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2420 109),(R Z6512 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,(R Z7662 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4616 u38 38) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5624 u38 38) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2578 49),(R Z6821 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3295,(R (R Z7801 u44 44) u108 108),Z3295,Z3295⟩⟩,⟨⟨Z907,Z4888,Z907,Z907⟩,⟨Z1850,Z5776,Z1850,Z1850⟩,⟨(R Z2759 u38 38),(R Z7118 u92 92),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,⟨Z1128,(R Z5366 u96 96),Z1128,Z1128⟩,⟨(R Z2212 u44 44),Z6256,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2947,(R (R (R Z7515 u44 44) u92 92) u108 108),Z2947,Z2947⟩⟩,⟨⟨(R Z324 u39 39),Z4474,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R Z1354 u92 92),Z5522,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u80 Z2477 80),(R Z6568 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3051,(R (R Z7681 u24 24) u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4775 u38 38) u102 102),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5670,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6873 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3320,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z934,Z5215,Z934,Z934⟩,⟨(R u103 Z2004 103),(R (R Z5811 u38 38) u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2796,(R (R Z7156 u44 44) u108 108),Z2796,Z2796⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4218 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5400,Z1148,Z1148⟩,⟨(R u109 Z2314 109),(R Z6408 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2982,(R (R (R Z7571 u24 24) u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z353,(R (R (R Z4518 u38 38) u96 96) u102 102),Z353,Z353⟩,⟨Z1406,(R (R Z5556 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u113 Z2513 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z564,Z4823,Z564,Z564⟩,⟨(R Z1761 u102 102),Z5704,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2660,(R Z6974 u24 24),Z2660,Z2660⟩,Z3359⟩,⟨⟨Z983,Z5257,Z983,Z983⟩,⟨(R u103 Z2025 103),Z5960,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2828,Z7262,Z2828,Z2828⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R (R Z5268 u38 38) u102 102),Z989,Z989⟩,⟨Z2030,(R Z5986 u92 92),Z2030,Z2030⟩,⟨(R u103 Z2833 103),Z7269,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1181,Z5414,Z1181,Z1181⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2987,(R Z7580 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4531 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1412 u95 95),Z5571,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u113 Z2518 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7732 u64 64) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4829 u38 38) u102 102),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1788 u39 39),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2665,(R (R Z6981 u24 24) u64 64),Z2665,Z2665⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,Z5310,Z1022,Z1022⟩,⟨(R u45 Z2084 45),Z6068,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2876,(R Z7341 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z184 76),Z4304,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1237,Z5444,Z1237,Z1237⟩,⟨(R u109 Z2358 109),(R Z6476 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3011,(R (R Z7637 u24 24) u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4600 u38 38) u102 102),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1488 93),(R Z5605 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),(R Z6763 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,(R (R Z7778 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z4858 u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1825,(R Z5748 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z5343 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨Z2892,(R (R Z7381 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z276,Z4422,Z276,Z276⟩,⟨Z1307,Z5491,Z1307,Z1307⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3038,(R (R (R Z7667 u24 24) u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z499 76),Z4652,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u31 (R u29 Z1564 29) 31),(R Z5656 u96 96),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u49 Z2589 49),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3304,Z7813,Z3304,Z3304⟩⟩,⟨⟨Z923,Z5196,Z923,Z923⟩,⟨Z1860,Z5787,Z1860,Z1860⟩,⟨Z2773,(R (R Z7127 u64 64) u92 92),Z2773,Z2773⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4016 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,(R (R Z5373 u38 38) u102 102),Z1135,Z1135⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨Z2962,Z7535,Z2962,Z2962⟩⟩,⟨⟨(R u103 Z333 103),Z4491,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1359 u92 92),Z5529,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2495 49),Z6588,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3067,(R (R (R Z7698 u44 44) u92 92) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z544 76),Z4789,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1727,(R (R Z5679 u38 38) u102 102),Z1727,Z1727⟩,⟨Z2645,(R Z6900 u64 64),Z2645,Z2645⟩,⟨Z3328,(R Z7842 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z957,Z5230,Z957,Z957⟩,⟨(R u103 Z2010 103),Z5847,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2813 u39 39),(R Z7228 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z997,(R (R Z5280 u38 38) u102 102),Z997,Z997⟩,⟨Z2050,Z6000,Z2050,Z2050⟩,⟨Z2843,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R Z162 u12 12),Z4256,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1190,Z5419,Z1190,Z1190⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2991,(R Z7596 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z380,(R Z4550 u96 96),Z380,Z380⟩,⟨Z1418,Z5584,Z1418,Z1418⟩,⟨(R u49 Z2523 49),Z6668,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z7747 u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4837,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u103 Z1797 103),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2669,(R (R (R Z6985 u44 44) u92 92) u108 108),Z2669,Z2669⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R (R Z5318 u38 38) u102 102),Z1031,Z1031⟩,⟨(R u109 Z2121 109),Z6080,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2880,(R (R Z7355 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z190,Z4322,Z190,Z190⟩,⟨(R Z1248 u96 96),(R (R (R Z5455 u38 38) u96 96) u102 102),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u45 Z2383 45),(R (R Z6492 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3023,(R (R (R Z7645 u24 24) u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z402,(R (R Z4606 u38 38) u102 102),Z402,Z402⟩,⟨(R u93 Z1496 93),Z5612,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2556 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3259 u95 95),Z7783,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4871 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R (R Z5756 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z7098,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5353,Z1114,Z1114⟩,⟨(R Z2186 u108 108),(R Z6192 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2927 113),(R Z7500 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4434 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1327,Z5509,Z1327,Z1327⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6544 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3044,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z510 u78 78),Z4692,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u31 (R u29 Z1568 29) 31),(R Z5660 u96 96),(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2603 113),(R Z6847 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3313 u96 96),(R (R Z7820 u44 44) u108 108),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z927,Z5201,Z927,Z927⟩,⟨Z1867,(R (R Z5799 u38 38) u102 102),Z1867,Z1867⟩,⟨Z2782,Z7139,Z2782,Z2782⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z5383 u38 38) u102 102),Z1140,Z1140⟩,⟨(R Z2239 u108 108),(R Z6360 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2970,Z7542,Z2970,Z2970⟩⟩,⟨⟨(R u103 Z341 103),Z4499,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2506 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7706 u92 92),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4804 u38 38) u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1737 u38 38),Z5692,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2649,(R Z6947 u24 24),Z2649,Z2649⟩,Z3337⟩,⟨⟨Z962,Z5244,Z962,Z962⟩,⟨(R u103 Z2016 103),Z5851,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2818,(R Z7235 u24 24),Z2818,Z2818⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z5284 u38 38) u102 102),Z1004,Z1004⟩,⟨(R u103 Z2063 103),Z6008,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7320 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4270 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1198 u95 95),Z5428,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2329,(R (R Z6452 u24 24) u92 92),Z2329,Z2329⟩,⟨Z2995,Z7606,Z2995,Z2995⟩⟩,⟨⟨Z385,Z4564,Z385,Z385⟩,⟨Z1426,Z5588,Z1426,Z1426⟩,⟨(R u49 Z2528 49),(R Z6712 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3196,(R (R Z7751 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z724,Z4842,Z724,Z724⟩,⟨(R u103 Z1809 103),(R Z5734 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2673,(R (R Z7009 u44 44) u108 108),Z2673,Z2673⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5330,Z1038,Z1038⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨Z2884,Z7365,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z226 65),Z4347,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1253 u96 96),Z5472,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3029,(R (R Z7659 u24 24) u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4612 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),(R (R Z5621 u38 38) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R (R Z6811 u44 44) u108 108),Z2575,Z2575⟩,⟨Z3291,(R (R Z7798 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z894,(R (R Z4875 u38 38) u102 102),Z894,Z894⟩,⟨Z1845,(R (R Z5760 u38 38) u102 102),Z1845,Z1845⟩,⟨Z2749,(R Z7110 u24 24),Z2749,Z2749⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,Z5362,Z1122,Z1122⟩,⟨Z2203,(R Z6230 u64 64),Z2203,Z2203⟩,⟨(R u113 Z2939 113),(R Z7507 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨Z1350,Z5519,Z1350,Z1350⟩,⟨(R u80 Z2471 80),Z6560,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3048,(R (R Z7677 u24 24) u64 64),Z3048,Z3048⟩⟩,⟨⟨(R Z534 u12 12),Z4732,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5666,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6862 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3317,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z931,Z5207,Z931,Z931⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5808 u38 38) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2786 u102 102),(R Z7151 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4198,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1145,(R (R Z5388 u38 38) u102 102),Z1145,Z1145⟩,⟨(R u45 Z2302 45),(R Z6400 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2976,(R Z7556 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u103 Z345 103),Z4512,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1400,(R (R Z5553 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3089,(R (R (R Z7714 u44 44) u92 92) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z555,(R (R Z4817 u38 38) u102 102),Z555,Z555⟩,⟨Z1758,Z5699,Z1758,Z1758⟩,⟨Z2653,(R Z6960 u92 92),Z2653,Z2653⟩,Z3352⟩,⟨⟨Z971,Z5251,Z971,Z971⟩,⟨(R u103 Z2022 103),Z5869,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,(R (R Z7250 u44 44) u108 108),Z2822,Z2822⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,Z5302,Z1016,Z1016⟩,⟨Z2073,(R Z6028 u64 64),Z2073,Z2073⟩,⟨Z2871,(R (R Z7332 u24 24) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4280 u38 38) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1230,(R (R Z5434 u38 38) u102 102),Z1230,Z1230⟩,⟨(R u45 Z2335 45),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2999,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z391,(R (R Z4593 u38 38) u102 102),Z391,Z391⟩,⟨(R Z1438 u12 12),(R Z5598 u96 96),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2532 49),(R Z6730 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3206,(R Z7767 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z776 u95 95),(R Z4852 u96 96),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1819,(R Z5740 u96 96),Z1819,Z1819⟩,⟨Z2677,(R (R Z7046 u44 44) u108 108),Z2677,Z2677⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z5339,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2170,(R Z6128 u92 92),Z2170,Z2170⟩,⟨Z2888,(R (R Z7377 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z244,(R (R Z4386 u38 38) u102 102),Z244,Z244⟩,⟨(R u93 Z1292 93),(R (R Z5479 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2421 109),(R Z6524 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3033,(R Z7663 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4618 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5636,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u49 Z2579 49),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3296,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z908,Z4901,Z908,Z908⟩,⟨Z1851,Z5778,Z1851,Z1851⟩,⟨Z2762,(R Z7119 u92 92),Z2762,Z2762⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,⟨Z1131,(R Z5368 u96 96),Z1131,Z1131⟩,⟨Z2229,Z6260,Z2229,Z2229⟩,⟨Z2952,(R (R Z7521 u64 64) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z325 u39 39),Z4476,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1355 u92 92),(R (R Z5523 u38 38) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u80 Z2481 80),(R (R Z6574 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3052,(R (R Z7684 u24 24) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z539 76),Z4777,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6880 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3321,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z936,Z5219,Z936,Z936⟩,⟨(R u103 Z2006 103),(R (R Z5813 u38 38) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2808 u39 39),(R (R (R Z7157 u44 44) u64 64) u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4219 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z5401,Z1167,Z1167⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2983,(R Z7572 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z354,(R (R (R Z4519 u38 38) u96 96) u102 102),Z354,Z354⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z5557 u38 38) u102 102),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u113 Z2514 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7722 u64 64) u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4824,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1762,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1762,Z1762⟩,⟨Z2661,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2661,Z2661⟩,Z3382⟩,⟨⟨Z984,(R (R (R Z5259 u38 38) u96 96) u102 102),Z984,Z984⟩,⟨(R u103 Z2026 103),Z5968,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2829 103),(R Z7264 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z991,Z5275,Z991,Z991⟩,⟨Z2047,(R Z5988 u92 92),Z2047,Z2047⟩,⟨Z2835,(R (R Z7272 u44 44) u108 108),Z2835,Z2835⟩⟩,⟨⟨Z147,Z4242,Z147,Z147⟩,⟨Z1184,Z5415,Z1184,Z1184⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2988,(R (R (R Z7581 u44 44) u92 92) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4538 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,Z5580,Z1414,Z1414⟩,⟨(R u113 Z2519 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7734 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4831,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1789,Z1789⟩,⟨Z2666,(R Z6982 u92 92),Z2666,Z2666⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3816,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5314,Z1025,Z1025⟩,⟨(R u109 Z2110 109),Z6072,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R (R Z7342 u24 24) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z185 76),Z4308,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1240,(R (R Z5445 u38 38) u102 102),Z1240,Z1240⟩,⟨(R u109 Z2361 109),(R Z6480 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3018,(R (R Z7638 u24 24) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4602 u38 38) u102 102),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1493 93),(R Z5606 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),Z6766,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3242,(R (R Z7779 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4859 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R Z5750 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z7067 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),Z5345,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2183 u108 108),Z6152,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2893,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z285,(R Z4426 u96 96),Z285,Z285⟩,⟨Z1321,Z5492,Z1321,Z1321⟩,⟨(R (R Z2456 u44 44) u64 64),Z6538,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3041,(R (R (R Z7668 u24 24) u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z500 76),Z4656,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u31 (R u29 Z1565 29) 31),(R Z5657 u96 96),(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u49 Z2590 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3307,(R Z7814 u64 64),Z3307,Z3307⟩⟩,⟨⟨Z924,(R Z5197 u96 96),Z924,Z924⟩,⟨Z1863,Z5788,Z1863,Z1863⟩,⟨Z2775,(R (R Z7130 u44 44) u108 108),Z2775,Z2775⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1136,Z5378,Z1136,Z1136⟩,⟨(R Z2236 u108 108),Z6288,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,(R Z7538 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u103 Z335 103),Z4492,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1360,Z5530,Z1360,Z1360⟩,⟨(R u49 Z2496 49),Z6596,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7701 u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4790 u38 38) u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1733 u38 38),Z5688,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2646,Z6907,Z2646,Z2646⟩,⟨Z3331,(R Z7845 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z958,(R Z5236 u96 96),Z958,Z958⟩,⟨(R u103 Z2012 103),Z5848,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2815,(R (R (R Z7231 u24 24) u44 44) u108 108),Z2815,Z2815⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,(R (R Z5281 u38 38) u102 102),Z998,Z998⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6002 u44 44) u108 108),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2846,(R Z7291 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z163 u12 12),Z4258,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R (R Z5422 u38 38) u102 102),Z1193,Z1193⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2992,(R (R Z7598 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4554 u38 38) u102 102),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1420,Z5585,Z1420,Z1420⟩,⟨(R u49 Z2524 49),(R Z6672 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R Z7748 u44 44) u108 108),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4838 u96 96),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u103 Z1798 103),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2670,(R Z6986 u92 92),Z2670,Z2670⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,Z5324,Z1034,Z1034⟩,⟨(R u109 Z2122 109),Z6084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2881,Z7362,Z2881,Z2881⟩⟩,⟨⟨Z194,(R Z4326 u96 96),Z194,Z194⟩,⟨(R Z1249 u96 96),(R Z5457 u96 96),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u45 Z2385 45),(R Z6496 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3024,(R (R Z7651 u24 24) u64 64),Z3024,Z3024⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4607 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5614,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R Z6805 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3260 u95 95),(R Z7786 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4872 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R (R Z5757 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2731,(R (R Z7100 u44 44) u108 108),Z2731,Z2731⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R Z5354 u38 38) u102 102),(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z2187,(R (R Z6208 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R (R Z7501 u24 24) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4435 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z5512 u38 38) u102 102),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6548,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3045,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨(R u31 (R u29 Z1569 29) 31),(R Z5661 u96 96),(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u113 Z2604 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3314 u96 96),(R (R Z7821 u44 44) u108 108),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z928,Z5204,Z928,Z928⟩,⟨(R Z1868 u108 108),(R (R Z5800 u38 38) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2783 u102 102),Z7140,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1142,(R (R Z5385 u38 38) u102 102),Z1142,Z1142⟩,⟨(R Z2240 u108 108),(R (R Z6376 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2972,(R (R Z7546 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u103 Z342 103),Z4500,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,(R Z5537 u96 96),Z1370,Z1370⟩,⟨(R u113 Z2507 113),Z6608,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3079,(R Z7708 u92 92),Z3079,Z3079⟩⟩,⟨⟨Z550,Z4813,Z550,Z550⟩,⟨Z1752,Z5694,Z1752,Z1752⟩,⟨Z2650,(R Z6948 u92 92),Z2650,Z2650⟩,Z3339⟩,⟨⟨Z967,Z5245,Z967,Z967⟩,⟨(R u103 Z2019 103),Z5857,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),(R Z7240 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z5294,Z1005,Z1005⟩,⟨(R u103 Z2064 103),Z6012,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7323,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z167 u12 12),(R Z4272 u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1199 u95 95),Z5429,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z2330 45),(R Z6456 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2996,(R (R Z7612 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z386,Z4568,Z386,Z386⟩,⟨Z1428,(R (R Z5589 u38 38) u102 102),Z1428,Z1428⟩,⟨(R u49 Z2529 49),(R Z6719 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3198,(R (R Z7752 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4846,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u103 Z1810 103),(R Z5735 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2674,(R Z7015 u64 64),Z2674,Z2674⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1039 u92 92),(R (R Z5331 u38 38) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2157 u44 44),(R Z6122 u24 24),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2885,Z7366,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z227 65),Z4371,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R Z5474 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3030,(R (R (R Z7660 u24 24) u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨Z455,(R (R Z4614 u38 38) u102 102),Z455,Z455⟩,⟨(R u93 Z1533 93),(R (R Z5622 u38 38) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),(R Z6817 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3292,(R (R Z7799 u44 44) u108 108),Z3292,Z3292⟩⟩,⟨⟨Z904,Z4886,Z904,Z904⟩,⟨Z1847,Z5769,Z1847,Z1847⟩,⟨(R Z2755 u38 38),(R (R (R Z7111 u24 24) u44 44) u108 108),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5363 u96 96),Z1124,Z1124⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨Z2942,(R (R Z7511 u24 24) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z308,(R Z4470 u96 96),Z308,Z308⟩,⟨Z1351,Z5520,Z1351,Z1351⟩,⟨Z2475,Z6564,Z2475,Z2475⟩,⟨Z3049,(R Z7678 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R Z535 u12 12),Z4771,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5668,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3318,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z932,Z5212,Z932,Z932⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5809 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R (R Z7152 u44 44) u108 108),Z2787,Z2787⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4208,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,(R (R Z5389 u38 38) u102 102),Z1146,Z1146⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6404 u24 24),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2978,(R (R Z7567 u24 24) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u103 Z346 103),(R Z4515 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1401,(R (R Z5554 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2511 113),(R Z6628 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3099 u108 108),(R (R (R Z7715 u44 44) u92 92) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z556,Z4819,Z556,Z556⟩,⟨(R Z1759 u102 102),Z5701,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2654,Z6963,Z2654,Z2654⟩,Z3355⟩,⟨⟨Z979,Z5252,Z979,Z979⟩,⟨(R u103 Z2023 103),Z5870,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2823 103),(R (R Z7258 u44 44) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5306,Z1018,Z1018⟩,⟨Z2074,Z6032,Z2074,Z2074⟩,⟨Z2873,(R Z7334 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z181 76),Z4288,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1231,Z5436,Z1231,Z1231⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3005,(R Z7622 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z392,(R (R Z4595 u38 38) u102 102),Z392,Z392⟩,⟨(R u93 Z1485 93),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),(R Z6736 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3207,(R Z7768 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4854 u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1821,(R Z5744 u96 96),Z1821,Z1821⟩,⟨Z2678,Z7055,Z2678,Z2678⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z5340,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨Z2889,(R (R Z7378 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z247,(R (R Z4388 u38 38) u102 102),Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R Z5480 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6528 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3034,(R Z7664 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4619 u38 38) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5650,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u49 Z2586 49),(R Z6823 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3298,Z7804,Z3298,Z3298⟩⟩,⟨⟨Z920,Z4902,Z920,Z920⟩,⟨Z1854,Z5781,Z1854,Z1854⟩,⟨Z2764,(R Z7120 u92 92),Z2764,Z2764⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4006 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,(R Z5369 u96 96),Z1132,Z1132⟩,⟨Z2230,(R (R Z6266 u44 44) u108 108),Z2230,Z2230⟩,⟨Z2953,(R (R Z7524 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z329,(R (R Z4478 u38 38) u102 102),Z329,Z329⟩,⟨(R Z1356 u92 92),Z5526,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2482 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3054,(R (R Z7686 u24 24) u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z541 76),Z4786,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5674 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R Z6882 u64 64),Z2626,Z2626⟩,⟨Z3323,(R Z7836 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z941,Z5223,Z941,Z941⟩,⟨(R u103 Z2007 103),(R (R Z5814 u38 38) u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2810 u39 39),(R (R Z7181 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4220 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,Z5409,Z1175,Z1175⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2984,(R Z7575 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z357,(R (R (R Z4520 u38 38) u96 96) u102 102),Z357,Z357⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5558 u38 38) u102 102),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u113 Z2515 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7726 u64 64) u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4825,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1763 u102 102),(R Z5713 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2662,(R Z6976 u24 24),Z2662,Z2662⟩,Z3385⟩,⟨⟨Z985,(R Z5263 u96 96),Z985,Z985⟩,⟨(R u103 Z2027 103),Z5978,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2830 103),(R (R Z7265 u44 44) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,(R (R Z5278 u38 38) u102 102),Z992,Z992⟩,⟨Z2048,Z5992,Z2048,Z2048⟩,⟨Z2840,(R (R Z7274 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z148,Z4248,Z148,Z148⟩,⟨Z1186,Z5416,Z1186,Z1186⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2989,(R (R Z7587 u64 64) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4539 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1415,Z5581,Z1415,Z1415⟩,⟨(R u113 Z2521 113),Z6656,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4835,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1791 u39 39),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2667,(R Z6983 u92 92),Z2667,Z2667⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z5315,Z1027,Z1027⟩,⟨(R u109 Z2115 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,(R Z7344 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z186,Z4310,Z186,Z186⟩,⟨Z1243,Z5447,Z1243,Z1243⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6484 u24 24),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3021,(R (R Z7641 u24 24) u92 92),Z3021,Z3021⟩⟩,⟨⟨Z398,(R (R Z4603 u38 38) u102 102),Z398,Z398⟩,⟨(R u93 Z1494 93),(R Z5607 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2554 113),Z6770,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3243,(R (R Z7780 u44 44) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4869 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,(R Z5751 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z7086,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,Z5349,Z1091,Z1091⟩,⟨(R Z2184 u108 108),(R Z6168 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),(R Z7489 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4427 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,Z5502,Z1322,Z1322⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6540,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3042,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z501 76),Z4679,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u31 (R u29 Z1566 29) 31),(R Z5658 u96 96),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3311,(R (R Z7818 u44 44) u108 108),Z3311,Z3311⟩⟩,⟨⟨Z925,Z5198,Z925,Z925⟩,⟨(R Z1865 u108 108),(R (R Z5797 u38 38) u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z7131,Z2778,Z2778⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,Z5380,Z1138,Z1138⟩,⟨(R Z2237 u108 108),(R Z6292 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2968,(R (R Z7539 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u103 Z336 103),Z4494,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u31 Z1365 31),Z5531,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u49 Z2498 49),(R Z6600 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7704 u64 64) u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4796,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1735 u38 38),Z5689,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,Z6909,Z2647,Z2647⟩,⟨Z3333,(R Z7852 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z959,(R (R Z5238 u38 38) u102 102),Z959,Z959⟩,⟨(R u103 Z2013 103),Z5849,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2816 103),(R Z7232 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5282 u38 38) u102 102),Z999,Z999⟩,⟨(R u103 Z2061 103),(R (R Z6004 u44 44) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,Z7311,Z2852,Z2852⟩⟩,⟨⟨Z164,Z4262,Z164,Z164⟩,⟨(R Z1195 u95 95),Z5424,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 Z2326 109),(R Z6448 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2993,(R Z7604 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z382,(R (R Z4555 u38 38) u102 102),Z382,Z382⟩,⟨Z1422,Z5586,Z1422,Z1422⟩,⟨(R u49 Z2525 49),Z6680,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R Z7749 u44 44) u108 108),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4839,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1799,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1799,Z1799⟩,⟨Z2671,(R (R Z6994 u44 44) u108 108),Z2671,Z2671⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R Z1036 u92 92),Z5326,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2133,Z6092,Z2133,Z2133⟩,⟨Z2882,(R (R Z7363 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4334 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1251 u96 96),(R Z5461 u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u45 Z2386 45),(R Z6500 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3026,(R (R (R Z7653 u24 24) u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4608 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5616,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),(R Z6806 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3261 u95 95),Z7792,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4873 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1839 u44 44),(R (R Z5758 u38 38) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2734,(R Z7108 u24 24),Z2734,Z2734⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z5358,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R Z2188 u108 108),Z6224,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2933 113),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4436 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1341,Z5517,Z1341,Z1341⟩,⟨Z2469,Z6552,Z2469,Z2469⟩,⟨Z3046,(R Z7673 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z528,Z4709,Z528,Z528⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z5662 u96 96),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),(R Z6855 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3315 u96 96),(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z929,Z5205,Z929,Z929⟩,⟨(R Z1869 u108 108),(R (R Z5801 u38 38) u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2784 u102 102),Z7143,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4190,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1143,(R (R Z5386 u38 38) u102 102),Z1143,Z1143⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨Z2973,(R (R Z7549 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z343,Z4504,Z343,Z343⟩,⟨Z1380,(R (R Z5542 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u113 Z2508 113),Z6612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3080,(R Z7709 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z551,Z4814,Z551,Z551⟩,⟨Z1753,Z5697,Z1753,Z1753⟩,⟨Z2651,(R (R Z6952 u44 44) u108 108),Z2651,Z2651⟩,Z3341⟩,⟨⟨Z968,(R Z5247 u96 96),Z968,Z968⟩,⟨(R u103 Z2020 103),Z5859,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2820,(R (R (R Z7241 u44 44) u92 92) u108 108),Z2820,Z2820⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,Z5295,Z1009,Z1009⟩,⟨(R u103 Z2065 103),Z6016,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2867,Z7324,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z175 76),Z4274,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1200 u95 95),Z5430,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 Z2332 45),(R Z6460 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2997,(R (R Z7613 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z387 80),Z4584,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1431,Z5591,Z1431,Z1431⟩,⟨(R u49 Z2530 49),(R Z6720 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3201,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z755 80),Z4848,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1815,(R Z5736 u96 96),Z1815,Z1815⟩,⟨Z2675,(R (R Z7016 u44 44) u108 108),Z2675,Z2675⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u92 92),Z5337,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2158 u44 44),(R Z6124 u24 24),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2886,Z7368,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),Z4375,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R Z5476 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6510 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3031,(R Z7661 u24 24),Z3031,Z3031⟩⟩,⟨⟨Z459,(R (R Z4615 u38 38) u102 102),Z459,Z459⟩,⟨(R u93 Z1535 93),(R (R Z5623 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3293,(R (R Z7800 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z906,Z4887,Z906,Z906⟩,⟨Z1848,Z5773,Z1848,Z1848⟩,⟨(R Z2757 u38 38),(R (R Z7117 u24 24) u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1127,Z1127⟩,⟨(R Z2210 u44 44),(R Z6248 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2946,(R Z7514 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z323 u39 39),(R Z4471 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1353,(R Z5521 u96 96),Z1353,Z1353⟩,⟨(R u80 Z2476 80),(R Z6566 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3050,(R Z7679 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R Z536 u12 12),Z4774,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5669,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3319,(R (R Z7830 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z933,(R (R Z5213 u38 38) u102 102),Z933,Z933⟩,⟨(R u109 Z1917 109),(R (R Z5810 u38 38) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2789,(R (R Z7154 u44 44) u108 108),Z2789,Z2789⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4212 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1147,Z5399,Z1147,Z1147⟩,⟨(R u109 Z2313 109),(R Z6406 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R Z7570 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z347,(R Z4516 u96 96),Z347,Z347⟩,⟨Z1402,(R (R Z5555 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u113 Z2512 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3100 u92 92),(R (R (R Z7716 u44 44) u92 92) u108 108),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z557,Z4822,Z557,Z557⟩,⟨(R Z1760 u102 102),Z5702,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2659,(R (R Z6971 u24 24) u92 92),Z2659,Z2659⟩,Z3357⟩,⟨⟨Z980,Z5255,Z980,Z980⟩,⟨(R u103 Z2024 103),Z5956,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2827 103),Z7261,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z5307,Z1019,Z1019⟩,⟨Z2075,Z6052,Z2075,Z2075⟩,⟨Z2874,(R Z7335 u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z182 76),Z4297,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1233,Z5442,Z1233,Z1233⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6470 u24 24),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3006,(R (R Z7635 u24 24) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4596 u38 38) u102 102),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1486 93),(R Z5601 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),(R Z6737 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3208,(R (R Z7769 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4856 u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1822,(R Z5746 u96 96),Z1822,Z1822⟩,⟨Z2679,Z7059,Z2679,Z2679⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5341 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2179,(R (R Z6144 u44 44) u108 108),Z2179,Z2179⟩,⟨Z2890,(R (R Z7379 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u14 Z249 14),Z4395,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1299 93),Z5489,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6530 u64 64) u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3035,(R Z7665 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4620 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u31 (R u29 Z1556 29) 31),(R Z5653 u96 96),(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u49 Z2587 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3301,(R Z7807 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z921,Z4903,Z921,Z921⟩,⟨Z1856,Z5782,Z1856,Z1856⟩,⟨Z2769,(R (R (R Z7121 u44 44) u92 92) u108 108),Z2769,Z2769⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4010,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,(R Z5370 u96 96),Z1133,Z1133⟩,⟨Z2231,(R (R Z6268 u44 44) u108 108),Z2231,Z2231⟩,⟨Z2958,(R Z7530 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4479 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1357 u92 92),Z5527,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3056,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u76 Z542 76),Z4787,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5675 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z6889 u24 24),Z2628,Z2628⟩,⟨Z3324,(R Z7839 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z945,(R (R Z5226 u38 38) u102 102),Z945,Z945⟩,⟨(R u103 Z2008 103),(R (R Z5815 u38 38) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2811 u39 39),(R (R Z7208 u44 44) u108 108),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4228,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,Z5411,Z1177,Z1177⟩,⟨(R u109 Z2317 109),Z6420,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2985,(R Z7576 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z360,(R Z4528 u96 96),Z360,Z360⟩,⟨(R (R Z1409 u92 92) u95 95),Z5568,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u113 Z2516 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7729 u64 64) u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4826,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1765,(R Z5714 u96 96),Z1765,Z1765⟩,⟨Z2663,(R Z6977 u24 24),Z2663,Z2663⟩,Z3388⟩,⟨⟨Z986,(R Z5265 u96 96),Z986,Z986⟩,⟨(R u103 Z2028 103),Z5980,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2831,Z7266,Z2831,Z2831⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31501 ok31501)
