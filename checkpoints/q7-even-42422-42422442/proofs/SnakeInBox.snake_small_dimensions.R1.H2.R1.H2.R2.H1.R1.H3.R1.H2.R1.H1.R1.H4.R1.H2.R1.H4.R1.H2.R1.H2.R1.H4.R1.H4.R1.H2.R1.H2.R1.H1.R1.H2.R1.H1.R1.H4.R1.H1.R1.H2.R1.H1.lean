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
private def s28582 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530189774888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122056462221454) (lf 7379409283991684235292) (lf 122056462221454) (lf 122056462221454)) (node (lf 59928551710789) (lf 7896026214343152943150) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 114360350015526) (lf 16577880275) (lf 16577880275))) (node (node (lf 110511187435657) (lf 1008922871206674499) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 9298113862040845713436) (lf 3154485291) (lf 3154485291)) (node (lf 117112149942421) (lf 123157516910646) (lf 117112149942421) (lf 117112149942421)) (lf 3293443)) (node (node (lf 783713206245908618) (lf 774698308261478416) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 99517816152213) (lf 918821192918990878) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 8707538817509052563464) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 7822230220957683957892) (lf 711652311524687896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734412161093) (lf 138549740404776) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9003083042754686468110) (lf 16577781927) (lf 16577781927)) (lf 819734300642795536))) (node (node (node (lf 4630814725) (lf 13087653934) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 8264898035527627112476) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871693) (lf 9298077843139431333934) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 129755526299716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13624270987) (lf 6420151563962208682000) (lf 13624270987) (lf 13624270987)) (node (lf 11611234469) (lf 756691606333358110) (lf 11611234469) (lf 11611234469)) (node (lf 12618104422856248672278) (lf 954873079682203720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522833)) (node (node (lf 114908697059465) (lf 9297969740255699828752) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 6641602578033813061672) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818512) (lf 91268592222216) (lf 193520556818512) (lf 193520556818512)) (lf 3539291)) (node (node (lf 118208171548823) (lf 8264916047727113371672) (lf 118208171548823) (lf 118208171548823)) (node (lf 8412634141899923931268) (lf 8264925065921484406828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108407095464) (lf 91270471270436) (lf 128108407095464) (lf 128108407095464)) (lf 1135014318145765392))) (node (node (node (lf 2617368583) (lf 13087719478) (lf 2617368583) (lf 2617368583)) (node (lf 100616656707719) (lf 7822203199355556839452) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750395921) (lf 8264961099116549947444) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805189939383) (lf 130855843250256) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 112710479093899) (lf 7822122127965194256400) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452199) (lf 7527055295275178770462) (lf 11745452199) (lf 11745452199)) (node (lf 778323) (lf 9298113888429124780108) (lf 778323) (lf 778323)) (lf 3178789)) (node (node (lf 15944596496403) (lf 918813496337596432) (lf 15944596496403) (lf 15944596496403)) (node (lf 434201) (lf 783718701655769128) (lf 434201) (lf 434201)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (lf 3457393)) (node (node (lf 7896026205551422750854) (lf 7527091320773662916632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 114362497499206) (lf 130307900154029) (lf 130307900154029)) (lf 918820090991370268))) (node (node (node (lf 22541129293829) (lf 954875276826345539) (lf 22541129293829) (lf 22541129293829)) (node (lf 7046766631) (lf 109961632350236) (lf 7046766631) (lf 7046766631)) (node (lf 5704933395) (lf 12080513076) (lf 5704933395) (lf 5704933395)) (lf 14020088509751603462204)) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7527091324072197799966) (lf 1466419) (lf 1466419)) (node (lf 6241820749) (lf 963886876006727764) (lf 6241820749) (lf 6241820749)) (lf 3178809)) (node (node (lf 117108525670547) (lf 6420169582758764707864) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107757) (lf 9297978760649094119464) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 9076842996352382992396) (lf 15369543845) (lf 15369543845)) (lf 3539325)) (node (node (lf 1279072875734867980) (lf 117657945423896) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 114912455598217) (lf 138550008840236) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877742) (lf 134155988795496) (lf 131407344877742) (lf 131407344877742)) (lf 918821190502998046)))) (node (node (node (node (lf 1597573) (lf 900827139401121836) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 8264852999531353325596) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 7527172397661583638574) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157))) (node (node (lf 7379382255801213173892) (lf 116561319690324) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 9298167905236374257692) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206549) (lf 8265105215404137693238) (lf 134705007206549) (lf 134705007206549)) (lf 3482023)) (node (node (lf 9346855575561) (lf 7527055287578597376016) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517749035156) (lf 123155906297886) (lf 99517749035156) (lf 99517749035156)) (node (lf 778327) (lf 107761266884616) (lf 778327) (lf 778327)) (lf 3424597)) (node (node (lf 17044108140551) (lf 7527028270378879615000) (lf 17044108140551) (lf 17044108140551)) (node (lf 97926681079912863791333380) (lf 9298113868637915480104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 134150351650836) (lf 7584161865) (lf 7584161865)) (lf 918841536031588368))) (node (node (node (lf 11074084997) (lf 1008901980485607470) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 7379472334386467536924) (lf 125906229436549) (lf 125906229436549)) (node (lf 121509793800333) (lf 11677859886) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135041812513849524) (lf 114362497499206) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 24740957888523) (lf 83572547584016) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611185293) (lf 6715389548831227346974) (lf 11611185293) (lf 11611185293)) (node (lf 135804653068487) (lf 9298122893429356281928) (lf 135804653068487) (lf 135804653068487)) (lf 3375389)) (node (node (lf 14026940557) (lf 8264961079325340647440) (lf 14026940557) (lf 14026940557)) (node (lf 135252212596902) (lf 94569274638376) (lf 135252212596902) (lf 135252212596902)) (node (lf 123709958095056) (lf 107761266884616) (lf 123709958095056) (lf 123709958095056)) (lf 3440993)) (node (node (lf 100615985488019) (lf 7527055291976643887128) (lf 100615985488019) (lf 100615985488019)) (node (lf 12027736542807803314182) (lf 7527082324569524437036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 135250937036836) (lf 15906726059) (lf 15906726059)) (lf 878301993096364056))) (node (node (node (lf 9597689991) (lf 107214598438966) (lf 9597689991) (lf 9597689991)) (node (lf 127005338427527) (lf 9297942725255005323292) (lf 127005338427527) (lf 127005338427527)) (node (lf 62127843385361) (lf 7896107282434980642868) (lf 62127843385361) (lf 62127843385361)) (node (lf 1112522164304265398) (lf 129757942218856) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95118293082253) (lf 6346391609265000529936) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8264925058224903012382) (lf 16040452263) (lf 16040452263)) (node (lf 1827037) (lf 1008918474234003532) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 15944596496389) (lf 123154966773776) (lf 15944596496389) (lf 15944596496389)) (node (lf 499763) (lf 98967321215016) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 91268860657676) (lf 7315693637) (lf 7315693637)) (lf 3375481)) (node (node (lf 1677910025) (lf 8264961083723387158552) (lf 1677910025) (lf 1677910025)) (node (lf 57729796874309) (lf 900814490990870572) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413930598604) (lf 127557308317776) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 954870333855924252))) (node (node (node (lf 40134926082057) (lf 1135019264605519939) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7822338307344378200092) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309215443) (lf 954862084565925940) (lf 16309215443) (lf 16309215443)) (lf 210014640652382)) (node (node (lf 25840603750411) (lf 7822176171160722800656) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 819742001116659742) (lf 16308936883) (lf 16308936883)) (node (lf 6241755165) (lf 1008923971792142422) (lf 6241755165) (lf 6241755165)) (lf 3522875)) (node (node (lf 117108525703317) (lf 7822122132363240767512) (lf 117108525703317) (lf 117108525703317)) (node (lf 516151) (lf 900812291967615016) (lf 516151) (lf 516151)) (node (lf 7986864231) (lf 1163278) (lf 7986864231) (lf 7986864231)) (lf 3441023)) (node (node (lf 14765236372) (lf 8265096191712208519192) (lf 14765236372) (lf 14765236372)) (node (lf 936859236700815496) (lf 8265105209906579554348) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856946281) (lf 135255768875116) (lf 62129856946281) (lf 62129856946281)) (lf 1008893184392585246)))) (node (node (node (node (lf 1597575) (lf 13087637548) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 6420223628153316507676) (lf 1466531) (lf 1466531)) (node (lf 100344827885064449117683724) (lf 8265042160611307880494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852564533) (lf 9003074048749571244070) (lf 7852564533) (lf 7852564533))) (node (node (lf 7379454317793767399556) (lf 123152819290179) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 6641584558137745408030) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 112163608428616) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529)) (node (node (lf 1224988445433233416) (lf 783705507516235792) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 127552476479496) (lf 15101321375) (lf 15101321375)) (lf 3408215)) (node (node (lf 47830836371463) (lf 756688307798474776) (lf 47830836371463) (lf 47830836371463)) (node (lf 112713432342661) (lf 9298167911833444024360) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807456308923179341512744) (lf 9076843000750429503508) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 954842291477438480))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 7895981168451274506268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132620) (lf 954858786031042606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 129755660517446) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7822194193255813709854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999917328870719638) (lf 116561923440716) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490077)) (node (node (lf 10134659219) (lf 109960827043856) (lf 10134659219) (lf 10134659219)) (node (lf 3691421737) (lf 774711502401011752) (lf 3691421737) (lf 3691421737)) (node (lf 1990885) (lf 114358336749576) (lf 1990885) (lf 1990885)) (lf 3539297)) (node (node (lf 118208171532423) (lf 8264925054926368129048) (lf 118208171532423) (lf 118208171532423)) (node (lf 1035945575462789314) (lf 8264952087519248678956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613)) (lf 963877532842246168))) (node (node (node (lf 10134610055) (lf 918844288233209928) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085556881) (lf 7822338320538517733428) (lf 123709085556881) (lf 123709085556881)) (node (lf 974953) (lf 130857722298476) (lf 974953) (lf 974953))) (node (node (lf 112710479093893) (lf 7379409277394614468624) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433773) (lf 7379508364282998194206) (lf 1433773) (lf 1433773)) (node (lf 1827019) (lf 14227996756) (lf 1827019) (lf 1827019)) (lf 3391789)) (node (node (lf 29139004465157) (lf 954842293356625936) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 9297969753449839362088) (lf 417835) (lf 417835)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 84122707067016) (lf 7822320290746845429784) (lf 84122707067016) (lf 84122707067016)) (node (lf 12101532530700077006856) (lf 7896125292435443646508) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1135037413527748780) (lf 135253889826896) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 107212853608476))) (node (node (node (lf 92919001325703) (lf 14362894422) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 9298077833243826683932) (lf 11342766217) (lf 11342766217)) (node (lf 1744981) (lf 1135006070466281524) (lf 1744981) (lf 1744981)) (lf 1720439936224313406)) (node (node (lf 96216999387275) (lf 6420241635954756255760) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 7896107270340352737310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980386013) (lf 76974940848136) (lf 16980386013) (lf 16980386013)) (lf 3293509)) (node (node (lf 99516339626117) (lf 6346391613663047041048) (lf 99516339626117) (lf 99516339626117)) (node (lf 565315) (lf 7896125290236420390952) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 135249460641806) (lf 6912794663) (lf 6912794663)) (lf 702640711203520528)) (node (node (lf 34636696838159) (lf 9298122867041077215256) (lf 34636696838159) (lf 34636696838159)) (node (lf 1044949476249731208) (lf 1135001672419770412) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657386792662171752) (lf 9002758795676143108132) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1134993975838007326)))) (node (node (node (node (lf 1597587) (lf 878300895061114926) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 7527028272577902870556) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 7822338317239982850094) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664576181) (lf 114362363281476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 5756068777307456864272) (lf 9597722763) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 92369580261406) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761367) (lf 117661166649416) (lf 1761367) (lf 1761367)) (lf 3375377)) (node (node (lf 1225023080250834952) (lf 7527082309176361648144) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 30239992635415) (lf 963857189192777758) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457348688) (lf 7305649318299359805448) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391835)) (node (node (lf 100615582834835) (lf 7527046284777389129752) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111747289221) (lf 7527055302971760164908) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542568) (lf 127553416003606) (lf 128108541542568) (lf 128108541542568)) (lf 79172353679376))) (node (node (node (lf 7231862348606289805445) (lf 98963563118627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 6715398554930970476572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395977) (lf 1008901981559586862) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 9076843028238220197958) (lf 974903) (lf 974903))) (node (node (lf 81000834017446539126980612) (lf 6641530507245635469328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567594852390) (lf 9297933719155262193694) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 138552156323916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440927)) (node (node (lf 14161207443) (lf 9298059812248247402512) (lf 14161207443) (lf 14161207443)) (node (lf 450601) (lf 7527055300772736909352) (lf 450601) (lf 450601)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547)) (lf 3178857)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1035945575395639430) (lf 7896026213243641315372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722466349) (lf 114362363281476) (lf 62129722466349) (lf 62129722466349)) (lf 711654507528044572))) (node (node (node (lf 13355901063) (lf 109958679560227) (lf 13355901063) (lf 13355901063)) (node (lf 2751782949) (lf 100066027552796) (lf 2751782949) (lf 2751782949)) (node (lf 123159329702032) (lf 9298077846437966217268) (lf 123159329702032) (lf 123159329702032)) (node (lf 1711436585663037532) (lf 9003074085033454960744) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 7526974222789667537028) (lf 711647913478176784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417385) (lf 7896017198347805163550) (lf 1417385) (lf 1417385)) (node (lf 6510321749) (lf 138552827412566) (lf 6510321749) (lf 6510321749)) (lf 3408175)) (node (node (lf 86321931657363) (lf 9298167898639304491024) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074925) (lf 7822239234749645635624) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 8781587004781436207116) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 1286173) (lf 7896125281440327368728) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 116559775957036) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584210991) (lf 1998964) (lf 7584210991) (lf 7584210991)) (lf 878297595452440606))) (node (node (node (lf 92919001325701) (lf 1597552) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 10469900316) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544308438262509879316) (lf 7896125297933001785398) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195139)) (node (node (lf 96217938911367) (lf 7527046280379342618640) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557072917) (lf 112160789856286) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 8559928836122088685576) (lf 14832803997) (lf 14832803997)) (lf 3457353)) (node (node (lf 6641530511650192507012) (lf 7526983234382605828120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1614019) (lf 116559507521576) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8781587005880947834894) (lf 15638257831) (lf 15638257831)) (lf 774698303698001936)) (node (node (lf 10671538318) (lf 6346391615862070296604) (lf 10671538318) (lf 10671538318)) (node (lf 15772246155) (lf 7896017207143898185774) (lf 15772246155) (lf 15772246155)) (node (lf 7986896947) (lf 8781695104366632828964) (lf 7986896947) (lf 7986896947)) (lf 878297596123529256))))) (node (node (node (node (node (lf 1106053) (lf 107213658914856) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7526983236581629083676) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 8264961095818015064110) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 8560226090190170095654) (lf 16577880243) (lf 16577880243))) (node (node (lf 110512261177481) (lf 1008922877850550356) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745468587) (lf 8265105201110486532124) (lf 11745468587) (lf 11745468587)) (node (lf 134704470319253) (lf 12214730806) (lf 134704470319253) (lf 134704470319253)) (lf 3416479)) (node (node (lf 783713206245908614) (lf 9297933711458680799248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573477) (lf 9298077834343338311710) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338135) (lf 9002686722688942260232) (lf 6510338135) (lf 6510338135)) (lf 3490125)) (node (node (lf 7822230220957885309060) (lf 9297870665461944008728) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 46734143692805) (lf 7896161319033439420456) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 1212436) (lf 15503777959) (lf 15503777959)) (lf 900799095143686160))) (node (node (node (lf 78582687194285503361908741) (lf 954858784151855150) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229469349) (lf 756690506821730332) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724033677) (lf 116559910174766) (lf 114912724033677) (lf 114912724033677)) (node (lf 134705544077493) (lf 130855037943876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13624500363) (lf 6641512492847125954576) (lf 13624500363) (lf 13624500363)) (node (lf 11611234445) (lf 9297915704756752678942) (lf 11611234445) (lf 11611234445)) (node (lf 135804116164807) (lf 9298113886230101524552) (lf 135804116164807) (lf 135804116164807)) (lf 3277077)) (node (node (lf 14026940559) (lf 7527091316375616405520) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418967) (lf 6715389554328785485864) (lf 135801968418967) (lf 135801968418967)) (node (lf 193520556802128) (lf 8707610875103090622472) (lf 193520556802128) (lf 193520556802128)) (lf 3318163)) (node (node (lf 100615582834823) (lf 774702706307989528) (lf 100615582834823) (lf 100615582834823)) (node (lf 8412670170696942895236) (lf 783720900679024684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 114360215797796) (lf 7449976939) (lf 7449976939)) (lf 702645109250031640))) (node (node (node (lf 4764852231) (lf 954863182198366262) (lf 4764852231) (lf 4764852231)) (node (lf 127005875314855) (lf 7895990175650529263644) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843418129) (lf 7527172400960118521908) (lf 62127843418129) (lf 62127843418129)) (node (lf 135805928259798) (lf 134154378182736) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 112711552835723) (lf 702640714223419408) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452175) (lf 95668115193886) (lf 11745452175) (lf 11745452175)) (node (lf 778315) (lf 8265105227498765598796) (lf 778315) (lf 778315)) (lf 3195173)) (node (node (lf 29139004465171) (lf 9298077826646756917264) (lf 29139004465171) (lf 29139004465171)) (node (lf 335897) (lf 9297942731852075089960) (lf 335897) (lf 335897)) (node (lf 8929278100447367282850) (lf 78074720927756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (node (lf 57729796874311) (lf 7822320301741961707564) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590605) (lf 1622086) (lf 139104127590605) (lf 139104127590605)) (lf 918841536836894748))) (node (node (node (lf 22541666230281) (lf 954875284275494988) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 7822320292945868685340) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 138550545711156) (lf 14430150867) (lf 14430150867)) (lf 16980549869)) (node (node (lf 17043571204107) (lf 7379454313390888255504) (lf 17043571204107) (lf 17043571204107)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 8389369941) (lf 1008922872280514644) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 117110136283283) (lf 6715317487938654404632) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107741) (lf 7527172394363048755240) (lf 8389107741) (lf 8389107741)) (node (lf 9003074085041038983332) (lf 7674521152677973508110) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359103)) (node (node (lf 10478164998020038557708) (lf 123155503644696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128106595131529) (lf 8265096202707324796972) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040935598) (lf 135255500439656) (lf 16040935598) (lf 16040935598)) (lf 10603749406)))) (node (node (node (node (lf 1138823) (lf 918841537910636588) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 711654510547943452) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 109962840309806) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679221) (lf 8707908129171172032550) (lf 7852679221) (lf 7852679221))) (node (node (lf 7379454313395251101828) (lf 1135023662652096579) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 1134992876326748188) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 963870383332311094) (lf 134704470204565) (lf 134704470204565)) (lf 3514795)) (node (node (lf 44531361898509) (lf 95667175669776) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152566751396) (lf 10604118046) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376054815) (lf 108860778528776) (lf 6376054815) (lf 6376054815)) (lf 3473749)) (node (node (lf 30238650343447) (lf 92369177608216) (lf 30238650343447) (lf 30238650343447)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161833) (lf 108861583835156) (lf 7584161833) (lf 7584161833)) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 1008913530592428078) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 7527046286976412385308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854109071898132676) (lf 138550143057966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1103514964915290292) (lf 8707800060372300988486) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 24740152582149) (lf 7822104113566684741648) (lf 24740152582149) (lf 24740152582149)) (node (lf 15906218149) (lf 7379472335485979164702) (lf 15906218149) (lf 15906218149)) (node (lf 135804653068439) (lf 1008916275210747976) (lf 135804653068439) (lf 135804653068439)) (lf 3391773)) (node (node (lf 14026940553) (lf 819734304535265296) (lf 14026940553) (lf 14026940553)) (node (lf 135252212596886) (lf 7822194198753371848744) (lf 135252212596886) (lf 135252212596886)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473761)) (node (node (lf 118208171532435) (lf 95667712540696) (lf 118208171532435) (lf 118208171532435)) (node (lf 98531217821732469624815622) (lf 98967589650476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787)) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 1135007169977540662) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 7379508363183486566428) (lf 127005875298439) (lf 127005875298439)) (node (lf 62128917192721) (lf 900818889037381684) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805122822326) (lf 130857453863016) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 112710479126669) (lf 6420178585559972954128) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452239) (lf 783713204097630238) (lf 16040452239) (lf 16040452239)) (node (lf 1810643) (lf 9298167931624653324364) (lf 1810643) (lf 1810643)) (lf 3309863)) (node (node (lf 29139004497941) (lf 9664593936) (lf 29139004497941) (lf 29139004497941)) (node (lf 499755) (lf 7822230227550390878248) (lf 499755) (lf 499755)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517)) (lf 3408249)) (node (node (lf 1677893641) (lf 819738702581776408) (lf 1677893641) (lf 1677893641)) (node (lf 44535120437257) (lf 9298059827641410191404) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413930598572) (lf 129756331606096) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 963856087936163868))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 7896125283639350624284) (lf 7046766601) (lf 7046766601)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (lf 210014640652350)) (node (node (lf 25840603750407) (lf 8264898028930557345808) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388627) (lf 7527172388865490616350) (lf 12282388627) (lf 12282388627)) (node (lf 8389369885) (lf 1135024762163953750) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 99516071190661) (lf 8264843990133075312664) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243487) (lf 9298059825442386935848) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 129751902421006) (lf 7449927751) (lf 7449927751)) (lf 3473791)) (node (node (lf 14765236364) (lf 954846691403137048) (lf 14765236364) (lf 14765236364)) (node (lf 8560226109437932765320) (lf 963864885774172204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856946257) (lf 135255903092846) (lf 62129856946257) (lf 62129856946257)) (lf 1008913529518686238)))) (node (node (node (node (lf 1204363) (lf 1008900880973979692) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 900815590502498350) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852433461) (lf 9076870032243798425638) (lf 7852433461) (lf 7852433461))) (node (node (lf 1138699) (lf 1135030259721961539) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 6715371534432717832222) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098995421161226388) (lf 7822338331533634011208) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3358987)) (node (node (lf 10035389073414974177288) (lf 9297942718657935556624) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691405351) (lf 954849989938020382) (lf 3691405351) (lf 3691405351)) (node (lf 14967038111) (lf 129751499767816) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 47832447049751) (lf 6420241640352802766872) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377215173) (lf 1134999473396514856) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 91269531746326) (lf 128108608430249) (lf 128108608430249)) (lf 954870333050617872))) (node (node (node (lf 11074183301) (lf 963869282075697204) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 9298113871936450363438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974963) (lf 130855172161606) (lf 974963) (lf 974963))) (node (node (lf 24740957888517) (lf 6198808649475800924176) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 7895981169550786134046) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 117661435084876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522845)) (node (node (lf 12013707411) (lf 7822320286348798918672) (lf 12013707411) (lf 12013707411)) (node (lf 3691421721) (lf 9297933724652820332584) (lf 3691421721) (lf 3691421721)) (node (lf 1876163) (lf 8707800026287440527368) (lf 1876163) (lf 1876163)) (lf 3195235)) (node (node (lf 118209782210711) (lf 783709905562746904) (lf 118209782210711) (lf 118209782210711)) (node (lf 963880284776317062) (lf 810742498443296812) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129722662957) (lf 130853024677926) (lf 62129722662957) (lf 62129722662957)) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 8264952078723155656732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085524113) (lf 7896125296833490157620) (lf 123709085524113) (lf 123709085524113)) (node (lf 958569) (lf 134156257230956) (lf 958569) (lf 958569))) (node (node (lf 112711552835717) (lf 7526983229984559317008) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468561) (lf 7527082316872943042590) (lf 11745468561) (lf 11745468561)) (node (lf 1728715) (lf 138552693194836) (lf 1728715) (lf 1728715)) (lf 3457325)) (node (node (lf 46732801187861) (lf 9298113855443775946768) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371881738282) (lf 7379517376979811090472) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 10268885140) (lf 900803495874592792) (lf 10268885140) (lf 10268885140)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1900648) (lf 1957999) (lf 1957999)) (lf 1134992876326379548))) (node (node (node (lf 110511187370119) (lf 15033172035) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637749927) (lf 116558702215196) (lf 15637749927) (lf 15637749927)) (node (lf 64327135043605) (lf 109963377180726) (lf 64327135043605) (lf 64327135043605)) (lf 2072801)) (node (node (lf 87420906365063) (lf 6641602564839673528336) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 8265042151815214858270) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 78074452492296) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 117108525670533) (lf 6420178589958019465240) (lf 117108525670533) (lf 117108525670533)) (node (lf 581699) (lf 8265060171711282511912) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463)) (lf 878287698908119056)) (node (node (lf 1288081172555022350) (lf 1008889886931681304) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1663051) (lf 7379508373079091216430) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 7305793448880598712356) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1135014319085289502)))) (node (node (node (node (lf 7158066364012550996100) (lf 819750793317302307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 92369446043676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 7896125293534955274286) (lf 114912724082829) (lf 114912724082829)) (node (lf 134706483601589) (lf 8707800059272789360708) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11476770955) (lf 5829855753602429288464) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 7822176178857304195102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426780905495) (lf 123158724870216) (lf 65426780905495) (lf 65426780905495)) (lf 3408145)) (node (node (lf 79724190736521) (lf 98965710602256) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 1008893185466564638) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348688) (lf 90169080578056) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440987)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (node (lf 125907840311429) (lf 95669054717996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1049465172316979368) (lf 130851950936086) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 79172353941520))) (node (node (node (lf 1105927) (lf 107214464221236) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 7379481341585722294300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843418185) (lf 9298167915131978907694) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 9003074066341757288518) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720907) (lf 6715317483540607893520) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328842320922066958) (lf 6641611579735509680158) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778333) (lf 7896161338824648720460) (lf 778333) (lf 778333)) (lf 3473695)) (node (node (lf 14161436819) (lf 112159850332176) (lf 14161436819) (lf 14161436819)) (node (lf 450585) (lf 95668786282536) (lf 450585) (lf 450585)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 7896026205551489900690) (lf 7896017195049270280216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1646665) (lf 819749697698054188) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 1605700) (lf 68726792233005) (lf 68726792233005)) (lf 878288799225069596))) (node (node (node (lf 13356032135) (lf 109964249923656) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 7822239228152575868956) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229187940496) (lf 116560312827956) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711436585663037500) (lf 9076870068527682142312) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7527046280383705464964) (lf 9297870661063897497616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417361) (lf 8264952079822667284510) (lf 1417361) (lf 1417361)) (node (lf 6510321741) (lf 15033303136) (lf 6510321741) (lf 6510321741)) (lf 3457327)) (node (node (lf 99516071190675) (lf 1134986279256981520) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074909) (lf 7896026211044618059816) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 9002947933666353479692) (lf 15906676901) (lf 15906676901)) (lf 3441021)) (node (node (lf 1279055281468375052) (lf 918817894384107544) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 114912455614601) (lf 117659287601196) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960495) (lf 2015350) (lf 7449960495) (lf 7449960495)) (lf 810734798842003486))) (node (node (node (lf 110511187370117) (lf 16912449603) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637749897) (lf 138548935098396) (lf 15637749897) (lf 15637749897)) (node (lf 12544308434414017740820) (lf 918834387058524214) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3219847)) (node (node (lf 6420178585566483398790) (lf 94567664025616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852171301) (lf 7822338308443889827870) (lf 7852171301) (lf 7852171301)) (node (lf 16980353229) (lf 9002677715489687502856) (lf 16980353229) (lf 16980353229)) (lf 3375437)) (node (node (lf 7822122132367603810436) (lf 86871619387416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1630403) (lf 117659019165736) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 127552879132686) (lf 16577847527) (lf 16577847527)) (lf 878296495001272336)) (node (node (lf 122056462221454) (lf 6420178592157042720796) (lf 122056462221454) (lf 122056462221454)) (node (lf 1053954476615417994) (lf 8264952088618760306734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 9003056033251550101540) (lf 16577896691) (lf 16577896691)) (lf 878301994170105896))))) (node (node (node (node (node (lf 1138821) (lf 1135014319756378152) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 86871887822876) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 819750797209681966) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 8707800042780114944038) (lf 16309182643) (lf 16309182643))) (node (node (lf 110512261243017) (lf 116555749425187) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 963856089681149980) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 138550679928886) (lf 134705007206597) (lf 134705007206597)) (lf 3449251)) (node (node (lf 783713206178758790) (lf 6715398548333900709904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 116558836432926) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 90169080578056) (lf 794719) (lf 794719)) (lf 3375445)) (node (node (lf 1237015) (lf 6346436649659320827928) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 8265096200508301541416) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 900827137522073616))) (node (node (node (lf 9463472261) (lf 1008901980485435427) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 6420241642551826022428) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323533) (lf 117659421818926) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135041812513980628) (lf 135253084520516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 909820592747806859) (lf 6715299469142098378768) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 15906218155) (lf 6420241643651337650206) (lf 15906218155) (lf 15906218155)) (node (lf 118211661586583) (lf 8265105225299742343240) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 9731940489) (lf 100065222246416) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 7379472340983537303592) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321425) (lf 9002758780282980319240) (lf 15101321425) (lf 15101321425)) (lf 3375457)) (node (node (lf 118207768879239) (lf 6641611576436974796824) (lf 118207768879239) (lf 118207768879239)) (node (lf 8412670172895966150788) (lf 9297942734051098345516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 1343524) (lf 16040960235) (lf 16040960235)) (lf 711652308504789016))) (node (node (node (lf 2617434119) (lf 963877534855512118) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 8264925057125391384604) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192777) (lf 109963242962996) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805928259766) (lf 135253889826896) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86321394720901) (lf 9297861653864642740240) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 7822203200455068467230) (lf 16040452267) (lf 16040452267)) (node (lf 680011) (lf 963882477960216652) (lf 680011) (lf 680011)) (lf 3309861)) (node (node (lf 46731190509587) (lf 116557896908816) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405152774043533336) (lf 7379508369780556333096) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (lf 3539313)) (node (node (lf 13745439023113) (lf 7822239225953552613400) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453641) (lf 7896107278036934131756) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 127556637229126) (lf 139104127590573) (lf 139104127590573)) (lf 10469531676))) (node (node (node (lf 40133852274697) (lf 1008918473160097859) (lf 40133852274697) (lf 40133852274697)) (node (lf 2751766537) (lf 900805694897848348) (lf 2751766537) (lf 2751766537)) (node (lf 16309199059) (lf 7896161325630509187124) (lf 16309199059) (lf 16309199059)) (lf 16980549853)) (node (node (lf 17043571204103) (lf 7527028265980833103888) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282405043) (lf 7896026205547059920926) (lf 12282405043) (lf 12282405043)) (node (lf 6241820701) (lf 9298167936022699835476) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 86321931657349) (lf 7526974227183351070744) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309039) (lf 109962437656616) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 82472901722126) (lf 7449944167) (lf 7449944167)) (lf 3383707)) (node (node (lf 121506572181645) (lf 10201464856) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107132035209) (lf 954857686519414828) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902830) (lf 130857722298476) (lf 16040902830) (lf 16040902830)) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 11543085091) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 9297870667660967264284) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 7822320302841473335342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566549) (lf 8781695105466144456742) (lf 8389566549) (lf 8389566549))) (node (node (lf 7379454317793297612932) (lf 117655261069347) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15771984011) (lf 6346436652957855711262) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653364932) (lf 1008906379606097974) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3547567)) (node (node (lf 44531361898505) (lf 7822203192758487072784) (lf 44531361898505) (lf 44531361898505)) (node (lf 134152566751380) (lf 138549069316126) (lf 134152566751380) (lf 134152566751380)) (node (lf 778271) (lf 114358336749576) (lf 778271) (lf 778271)) (lf 3539285)) (node (node (lf 47830836387863) (lf 7895963151853741735960) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926681115943859833552900) (lf 963862686750916648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 134150351650836) (lf 62129453998121) (lf 62129453998121)) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 107214061568046) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 94568469331996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8117504253868195217548) (lf 7896161322331974303790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298262528114529304756) (lf 9002947965552190685254) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24740957921293) (lf 8264825971336519286800) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 7527046288075924013086) (lf 15906218125) (lf 15906218125)) (node (lf 135804116066455) (lf 9298167929425630068808) (lf 135804116066455) (lf 135804116066455)) (lf 3440925)) (node (node (lf 936828446616682632) (lf 9297978747454954586128) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135252212498582) (lf 7895981175048344272936) (lf 135252212498582) (lf 135252212498582)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (lf 3490145)) (node (node (lf 118209782145171) (lf 7822203197156533583896) (lf 118209782145171) (lf 118209782145171)) (node (lf 127008023060679) (lf 7822230229749414133804) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 1359910) (lf 15772246187) (lf 15772246187)) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 918844280247222307) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 7527082315773431414812) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123709085556937) (lf 9298059832039456702516) (lf 123709085556937) (lf 123709085556937)) (node (lf 1112522164304265398) (lf 134155988795496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 112711552868493) (lf 6641539514444890226704) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 9297942726354516951070) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810635) (lf 117661971955796) (lf 1810635) (lf 1810635)) (lf 3326247)) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (node (lf 516147) (lf 7896017203845363302440) (lf 516147) (lf 516147)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549)) (lf 3424633)) (node (node (lf 84122774184073) (lf 9297978751853001097240) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 130855843250256) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 963877533110681628))) (node (node (node (lf 79791760605869319544422404) (lf 14228676692) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766245) (lf 8265060165114212745244) (lf 11342766245) (lf 11342766245)) (node (lf 16309182611) (lf 963869283820683316) (lf 16309182611) (lf 16309182611)) (lf 210014640521278)) (node (node (lf 9961448974183116652550) (lf 756683909751963664) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 15101305045) (lf 1135030259722092640) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 117108257235077) (lf 702645112269930520) (lf 117108257235077) (lf 117108257235077)) (node (lf 516143) (lf 112161460944936) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 130851414065166) (lf 7449927719) (lf 7449927719)) (lf 3506559)) (node (node (lf 120956816359564) (lf 8265105198911463276568) (lf 120956816359564) (lf 120956816359564)) (node (lf 1044945627757707400) (lf 1008900882047959084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913489) (lf 91270471270436) (lf 62129856913489) (lf 62129856913489)) (lf 86868935335966)))) (node (node (node (node (lf 1335435) (lf 107213927350316) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 6715371533333206204444) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939107644646129676) (lf 9298059828740921819182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329169461) (lf 108864805060676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 138546787516483) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 7379454321087469649950) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9003002017000365523092) (lf 918844282663174216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 1225023080250851340) (lf 6715425569931664982032) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3691307031) (lf 9298113863140357341214) (lf 3691307031) (lf 3691307031)) (node (lf 123160269340830) (lf 130851011411976) (lf 123160269340830) (lf 123160269340830)) (lf 3490135)) (node (node (lf 84023517546404981246148614) (lf 6641602569237720039448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117111478853765) (lf 6715398563727063498796) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474212521) (lf 108861718052886) (lf 128108474212521) (lf 128108474212521)) (lf 1008885487811190800))) (node (node (node (lf 13221666949) (lf 1008905279020490804) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 774704905331245084) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 8265105211006091182126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974951) (lf 134153707094086) (lf 974951) (lf 974951))) (node (node (lf 42333143932933) (lf 6346382602065745772560) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 8264916051025648255006) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108003719927611542) (lf 123158993305676) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359007)) (node (node (lf 14161191059) (lf 8265042144118633463824) (lf 14161191059) (lf 14161191059)) (node (lf 450613) (lf 6715398561528040243240) (lf 450613) (lf 450613)) (node (lf 1925351) (lf 9002947931467330224136) (lf 1925351) (lf 1925351)) (lf 3309923)) (node (node (lf 118209782145159) (lf 9297942723055982067736) (lf 118209782145159) (lf 118209782145159)) (node (lf 1035937878814244998) (lf 9297969755648862617644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930637) (lf 135251071254566) (lf 68727060930637) (lf 68727060930637)) (lf 107212585173016))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 810733702350274588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912656949392) (lf 8265060178308352278580) (lf 114912656949392) (lf 114912656949392)) (node (lf 206716105818216) (lf 135255903092846) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 112711552966797) (lf 86871082516496) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433769) (lf 98966650126366) (lf 1433769) (lf 1433769)) (node (lf 122060556353738) (lf 123159664394326) (lf 122060556353738) (lf 122060556353738)) (lf 3506477)) (node (node (lf 46732801122309) (lf 963849492611383312) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466539) (lf 7527091329569755938856) (lf 1466539) (lf 1466539)) (node (lf 15638241445) (lf 130851279847436) (lf 15638241445) (lf 15638241445)) (lf 3375485)) (node (node (lf 10268885128) (lf 9298059816646293913624) (lf 10268885128) (lf 10268885128)) (node (lf 128106595147973) (lf 918828889500385324) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211051) (lf 1933420) (lf 7584211051) (lf 7584211051)) (lf 1135014318951071772))) (node (node (node (lf 110512261111943) (lf 15033983072) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342749833) (lf 117658213859356) (lf 11342749833) (lf 11342749833)) (node (lf 12544308438262509879364) (lf 7896107283534492270646) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2064608)) (node (node (lf 96217938927759) (lf 6715389541134645952528) (lf 96217938927759) (lf 96217938927759)) (node (lf 3557187621) (lf 900806794409476126) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 6051171642093026263048) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 117110136348821) (lf 6641539518842936737816) (lf 117110136348821) (lf 117110136348821)) (node (lf 614467) (lf 918826690477129768) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 107761669537806) (lf 16577798375) (lf 16577798375)) (lf 711647910458277904)) (node (node (lf 1288081174635470870) (lf 1134990677303492632) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15772262603) (lf 7527082325669036064814) (lf 15772262603) (lf 15772262603)) (node (lf 1657386792662138960) (lf 127554355527716) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 774711497837576227)))) (node (node (node (node (lf 2483101701) (lf 900815587817930787) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 7822176177757792567324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130305886871749) (lf 8265060175009817395246) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664461525) (lf 9002947964452679057476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624254603) (lf 6198790635077291409424) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 7895963155152276619294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12618104422856248672326) (lf 13422690376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457297)) (node (node (lf 9731956877) (lf 7822230214356251344912) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258007) (lf 9298167906335885885470) (lf 65424633258007) (lf 65424633258007)) (node (lf 193520556818524) (lf 8707601867903835865096) (lf 193520556818524) (lf 193520556818524)) (lf 3473755)) (node (node (lf 87421443301511) (lf 7822194189957278826520) (lf 87421443301511) (lf 87421443301511)) (node (lf 8412670172896167502018) (lf 7822203208151649861676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1049465172316979368) (lf 114359276273686) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 107212048302096))) (node (node (node (lf 1006706695) (lf 12214255651) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 7527055294175667142684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388905489) (lf 1135002771931398190) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986667575) (lf 127557308317776) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 7379400270195359711248) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852366) (lf 6715398556030482104350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 761939) (lf 8265096220299510841420) (lf 761939) (lf 761939)) (lf 3490079)) (node (node (lf 945853788350218387) (lf 7822338300747308433424) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557105689) (lf 7895990182247599030312) (lf 3557105689) (lf 3557105689)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (lf 3375473)) (node (node (lf 7896026202252887867526) (lf 8264952076524132401176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535120453701) (lf 9297978762848117375020) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 127556503011396) (lf 139104127639757) (lf 139104127639757)) (lf 878296495806578716))) (node (node (node (lf 1122313) (lf 13690830915) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 7896026204447548293148) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839167571) (lf 117659824472116) (lf 5839167571) (lf 5839167571)) (lf 1711436585662906428)) (node (node (lf 7527046286980976582794) (lf 6346436645261274316816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1384593) (lf 810734801861902366) (lf 1384593) (lf 1384593)) (node (lf 8389402717) (lf 138553498501216) (lf 8389402717) (lf 8389402717)) (lf 3506479)) (node (node (lf 117108257235091) (lf 5829873772398985314328) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107765) (lf 8264961092519480180776) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (lf 3473789)) (node (node (lf 1279072873654419468) (lf 9298077831044803428376) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128106595147913) (lf 123156845821996) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 129757942218856) (lf 7449927727) (lf 7449927727)) (lf 819741998096760862))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 8265096193911231774748) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308438262509764628) (lf 116560447045686) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3227907)) (node (node (lf 711647915559436422) (lf 7822194185559232315408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852171285) (lf 7896125284738862252062) (lf 7852171285) (lf 7852171285)) (node (lf 14832738461) (lf 82472499068936) (lf 14832738461) (lf 14832738461)) (lf 3391821)) (node (node (lf 7822230220957885309074) (lf 7895918115857467949080) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1663171) (lf 123156577386536) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 134149948997646) (lf 16040911015) (lf 16040911015)) (lf 878297594512916496)) (node (node (lf 14899470486) (lf 6641539521041959993372) (lf 14899470486) (lf 14899470486)) (node (lf 1679437) (lf 100067235512366) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 9076843009546522525732) (lf 16443662547) (lf 16443662547)) (lf 900827139132686376))))) (node (node (node (node (node (lf 1204357) (lf 878297596391964716) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 7822131141761518780444) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 9297978763947629002798) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019665060905138) (lf 127554489745446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 6198790635083801870468) (lf 116555749425219) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 1008892085954936860) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253)) (lf 3457285)) (node (node (lf 1187857) (lf 7379481334988652527632) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 117658348077086) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338079) (lf 91268592222216) (lf 6510338079) (lf 6510338079)) (lf 3391829)) (node (node (lf 17044108140563) (lf 6420223625954293252120) (lf 17044108140563) (lf 17044108140563)) (node (lf 46734412128261) (lf 954855487496159272) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 130851816718356) (lf 1908841) (lf 1908841)) (lf 918813493921603600))) (node (node (node (lf 10000343173) (lf 1008901984982138926) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960629957) (lf 123156980039726) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135041812513980596) (lf 9076843027138708570180) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1155085) (lf 7526956208386795044880) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 6641602572536254922782) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804116164759) (lf 963880278936961096) (lf 135804116164759) (lf 135804116164759)) (lf 3277079)) (node (node (lf 114908697043081) (lf 7822239221555506102288) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617260679318) (lf 7527046293573482151976) (lf 100617260679318) (lf 100617260679318)) (node (lf 15101305041) (lf 7674728314962298044424) (lf 15101305041) (lf 15101305041)) (lf 3408225)) (node (node (lf 118209782161559) (lf 6715398552731947221016) (lf 118209782161559) (lf 118209782161559)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 127554355527716) (lf 15906726091) (lf 15906726091)) (lf 783709901133471768))) (node (node (node (lf 4765048839) (lf 1008906378532118582) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 783712104586002460) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 7822320306140008218676) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805928128694) (lf 8707908152260916215888) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 112709673787525) (lf 6198817656675055681552) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745419407) (lf 7895990176750040891422) (lf 11745419407) (lf 11745419407)) (node (lf 1558297154291384394) (lf 9298122895628379537484) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3162407)) (node (node (lf 46732801122323) (lf 117657408552976) (lf 46732801122323) (lf 46732801122323)) (node (lf 516157) (lf 7527082322370501181480) (lf 516157) (lf 516157)) (node (lf 7047258181) (lf 8559955859918876213260) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 1677910037) (lf 7896026202248525037592) (lf 1677910037) (lf 1677910037)) (node (lf 57729259986953) (lf 8265042159511796252716) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 1704016) (lf 139104127393965) (lf 139104127393965)) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 112163273179212) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766629) (lf 112160655638556) (lf 7046766629) (lf 7046766629)) (node (lf 14295916691) (lf 8265096207105371308084) (lf 14295916691) (lf 14295916691)) (lf 139104597410012)) (node (node (lf 25840603766799) (lf 92368640737296) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 8264961087021922041886) (lf 12148170899) (lf 12148170899)) (node (lf 8389369933) (lf 1135023662652325972) (lf 8389369933) (lf 8389369933)) (lf 3506491)) (node (node (lf 99516339658901) (lf 85772107743256) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309023) (lf 8265042157312772997160) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 114358739402766) (lf 7047274567) (lf 7047274567)) (lf 3408255)) (node (node (lf 10537304204) (lf 138548666662936) (lf 10537304204) (lf 10537304204)) (node (lf 1044949476249747652) (lf 9298113870836938735660) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407344877742) (lf 134156257230956) (lf 131407344877742) (lf 131407344877742)) (lf 954849988058832926)))) (node (node (node (node (lf 1335431) (lf 11543273516) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 6346436651858344083484) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 7896107279136445759534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389566517) (lf 9003056034351061729318) (lf 8389566517) (lf 8389566517))) (node (node (lf 7379454317793767399558) (lf 1135024762163740739) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633859947400709554314) (lf 6420223629252828135454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990909030104334484) (lf 1135007169977909302) (lf 990909030104334484) (lf 990909030104334484)) (lf 3383707)) (node (node (lf 44531361882121) (lf 8264925050528321617936) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152566636692) (lf 7896161313535881281566) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101321431) (lf 1114120) (lf 15101321431) (lf 15101321431)) (lf 3359063)) (node (node (lf 47832447000599) (lf 8264898033328603856920) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747322053) (lf 1008898683024703528) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047028777) (lf 9003056024455457079316) (lf 7047028777) (lf 7047028777)) (lf 954842291477176336))) (node (node (node (lf 11074117765) (lf 918841538447507508) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 7822194192156302082076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707800064226900869260) (lf 8265096203806836424750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135041811574325428) (lf 127556637229126) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 42333143965709) (lf 684626315713904656) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 1135017065582559304) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3473693)) (node (node (lf 1543675923) (lf 7527172381168909221904) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8264916056523206393896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 100615985488007) (lf 7895990173451506008088) (lf 100615985488007) (lf 100615985488007)) (node (lf 118210990497927) (lf 7896017206044386557996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1071986469458493610) (lf 127554489745446) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 963853888912908312))) (node (node (node (lf 13355786375) (lf 918844280247222339) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 98966515908636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912724066449) (lf 112162266251316) (lf 114912724066449) (lf 114912724066449)) (node (lf 974965) (lf 135255500439656) (lf 974965) (lf 974965))) (node (node (lf 95118293049477) (lf 6715326490739862650896) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071952929991475342) (lf 6715425577628246376478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827027) (lf 123159530176596) (lf 1827027) (lf 1827027)) (lf 3375405)) (node (node (lf 46732801155093) (lf 8265096187314162008080) (lf 46732801155093) (lf 46732801155093)) (node (lf 516139) (lf 810740299420041256) (lf 516139) (lf 516139)) (node (lf 15906709733) (lf 1146892) (lf 15906709733) (lf 15906709733)) (lf 3449251)) (node (node (lf 84122707067016) (lf 109961363914776) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729796874249) (lf 7822338316140471222316) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930401964) (lf 134154378182736) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 85769423708188))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 918820093407363100) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929188018558074372242) (lf 9298167918430513791028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 210014103650366)) (node (node (lf 87420906365067) (lf 9297915697060171284496) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 7822320294045380313118) (lf 16308920467) (lf 16308920467)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 117110136316053) (lf 6198817661073102192664) (lf 117110136316053) (lf 117110136316053)) (node (lf 516127) (lf 7822338313941447966760) (lf 516127) (lf 516127)) (node (lf 7986798631) (lf 134149948997646) (lf 7986798631) (lf 7986798631)) (lf 3539327)) (node (node (lf 1302559) (lf 963853890657894424) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747592) (lf 9298167914032467279916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722695761) (lf 8707610890496253411364) (lf 62129722695761) (lf 62129722695761)) (lf 107212987826206)))) (node (node (node (node (lf 1597579) (lf 1135014320024813612) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 7379454319987958022172) (lf 29140078338053) (lf 29140078338053)) (node (lf 100344827939109294114897932) (lf 112161863598126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664576213) (lf 9002902928456405270596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9814001136676590682123) (lf 138551552344176) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 11068532865973856059428) (lf 7527028273677414498334) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1098999269653250196) (lf 9298077857433082495048) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244303)) (node (node (lf 1225023080250851336) (lf 7379508356586416799760) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7986405415) (lf 8265105202209998159902) (lf 7986405415) (lf 7986405415)) (node (lf 1843297) (lf 135249057988616) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 87421443301523) (lf 6715389545532692463640) (lf 87421443301523) (lf 87421443301523)) (node (lf 125908377247941) (lf 7379481350381815316524) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542600) (lf 1228822) (lf 128108541542600) (lf 128108541542600)) (lf 1008913528579162128))) (node (node (node (lf 13221798021) (lf 1008913530995081268) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 963865985285799982) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 135253218738246) (lf 974935) (lf 974935))) (node (node (lf 42334217805837) (lf 6420169578360718196752) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142112669538808283150) (lf 774706004842872862) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553853078) (lf 13691125836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3408159)) (node (node (lf 12013723795) (lf 900799097828081680) (lf 12013723795) (lf 12013723795)) (node (lf 3691323417) (lf 7379481348182792060968) (lf 3691323417) (lf 3691323417)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887)) (lf 3342691)) (node (node (lf 6715326495144419672198) (lf 7527082313574408159256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8486466154191170060422) (lf 100067101294636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 108864805060676) (lf 68727060930605) (lf 68727060930605)) (lf 1134990677303123992))) (node (node (node (lf 11208417415) (lf 963880277192015907) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 7527091322972686172188) (lf 1384489) (lf 1384489)) (node (lf 123159329734800) (lf 918833287546896436) (lf 123159329734800) (lf 123159329734800)) (node (lf 2072701) (lf 135256305746036) (lf 2072701) (lf 2072701))) (node (node (lf 6346382602072256233604) (lf 7822131135164449013776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433745) (lf 7822230222052832739358) (lf 1433745) (lf 1433745)) (node (lf 1810525) (lf 14362214486) (lf 1810525) (lf 1810525)) (lf 3359023)) (node (node (lf 83418980840614172431630340) (lf 1008885488885170192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1458346) (lf 100066832859176) (lf 1458346) (lf 1458346)) (node (lf 16443613413) (lf 8707800028486463782924) (lf 16443613413) (lf 16443613413)) (lf 3391869)) (node (node (lf 10268868744) (lf 112160387203096) (lf 10268868744) (lf 10268868744)) (node (lf 110514274869385) (lf 9298077842039919706156) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211047) (lf 1949806) (lf 7584211047) (lf 7584211047)) (lf 756691603313459230))) (node (node (node (lf 84122371432581) (lf 917571) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637749925) (lf 123155772080156) (lf 15637749925) (lf 15637749925)) (node (lf 12544200348022960848916) (lf 112162400469046) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3162371)) (node (node (lf 96217938911371) (lf 7379472327789397770256) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852171315) (lf 9298059819944828796958) (lf 7852171315) (lf 7852171315)) (node (lf 16980353237) (lf 78074452492296) (lf 16980353237) (lf 16980353237)) (lf 3342663)) (node (node (lf 117110136283269) (lf 7379409281792660979736) (lf 117110136283269) (lf 117110136283269)) (node (lf 680003) (lf 9298077839840896450600) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 108861181181966) (lf 15638257863) (lf 15638257863)) (lf 878288798419763216)) (node (node (lf 1288081174635470862) (lf 6198817663272125448220) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 13758980235) (lf 98967723868206) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792527921232) (lf 8707908128071660404772) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 878296496611885096)))) (node (node (node (node (lf 1409392645) (lf 11677491246) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 7895963154052764991516) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 918829989012013102) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 127556503011396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 6346364587667236257808) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 8264898036627138740254) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12617996332616565440534) (lf 138551887888456) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3490065)) (node (node (lf 9731956873) (lf 810727105280507920) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 1134993975838375966) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 7674593206973476683784) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490139)) (node (node (lf 100615985504407) (lf 7895981166252251250712) (lf 100615985504407) (lf 100615985504407)) (node (lf 7822338331541218279556) (lf 7895990184446622285868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541313192) (lf 8560226081394077073430) (lf 128108541313192) (lf 128108541313192)) (lf 1134986279256612880))) (node (node (node (lf 1543626759) (lf 12214362166) (lf 1543626759) (lf 1543626759)) (node (lf 100617059377319) (lf 95667980976156) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192781) (lf 100067638165556) (lf 62128917192781) (lf 62128917192781)) (node (lf 135805995245751) (lf 129756331606096) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95118293049483) (lf 85771570872336) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 7379481342685233922078) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 761931) (lf 954875278705459276) (lf 761931) (lf 761931)) (lf 3522847)) (node (node (lf 1220629) (lf 8265060158517142978576) (lf 1220629) (lf 1220629)) (node (lf 434217) (lf 8264925063722461151272) (lf 434217) (lf 434217)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851)) (lf 3408241)) (node (node (lf 7896026205551489900678) (lf 810731503327019032) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639725) (lf 129755526299716) (lf 139104127639725) (lf 139104127639725)) (lf 878297595318222876))) (node (node (node (lf 13745036271623) (lf 13691805772) (lf 13745036271623) (lf 13745036271623)) (node (lf 2751782921) (lf 7527172387765978988572) (lf 2751782921) (lf 2751782921)) (node (lf 7718215763) (lf 123157382692916) (lf 7718215763) (lf 7718215763)) (lf 1711436585126035516)) (node (node (lf 7527046286980976582788) (lf 6420223621556246741008) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 95669055717520) (lf 9297969747952281223198) (lf 95669055717520) (lf 95669055717520)) (node (lf 6510321693) (lf 16912449648) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 99516339626131) (lf 6346382606463792283672) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 819747498674798632) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 8781695091172493295628) (lf 16443547813) (lf 16443547813)) (lf 3506557)) (node (node (lf 1279072875734867988) (lf 116558433779736) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 128107132035269) (lf 11543642156) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040935654) (lf 130857453863016) (lf 16040935654) (lf 16040935654)) (lf 900806791725080606))) (node (node (node (lf 92919001391241) (lf 963886874261880899) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 954848890426392604) (lf 1400875) (lf 1400875)) (node (lf 134704470319301) (lf 117659958689846) (lf 134704470319301) (lf 134704470319301)) (lf 3260675)) (node (node (lf 783705509597364358) (lf 8264916043329066860560) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 8265060166213724373022) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16980353181) (lf 82472499068936) (lf 16980353181) (lf 16980353181)) (lf 3440973)) (node (node (lf 7822230218758660702340) (lf 8264852997332330070040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1728707) (lf 11275206696) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 135249460641806) (lf 16577781959) (lf 16577781959)) (lf 878300893047848976)) (node (node (lf 14899470478) (lf 6715326497336932417564) (lf 14899470478) (lf 14899470478)) (node (lf 44535388921925) (lf 7822239238048180518958) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662515) (lf 7305793449980110340134) (lf 16443662515) (lf 16443662515)) (lf 918841537642201128))))))
set_option maxRecDepth 524288 in
private def p28582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c399852a9f4315d42cc4253841a094a79dc57707aa154c2ce456f8ade3cea7cfc3d50b2d12de25b85c89f3b17ec33186249f371a7c35b4f9985160d5a244c4890cca18927cbc5fb0c853e562bc82730b313e4637a8f9104713e4e15183569f231c8c3654f8f89a210aa2f3c53b0bcd1ce637987389f1b172c25bc53b0c4912d625a84cf096d1afe02d86be9f17118c2594f898bf615742a14e8b86f23a2a7c3c0250236192a3a3c62505d218a234bc7470d2d3e160038003036d1cee00181b887630dec1d846a78e761a9a7c1c05507693e06282836f1eff19b47bece6903e93dee2768f798a1e14a276fc05b1dbd3dde0d0851309653dd6226862e9ee70094043800b01b506fe0e58d82837706fc00681ba9ee33dc413582651b4d3dc668882671a093dbe105802f0455071e6c181c71b2d3db609881788c5f13b429446298c5e14c431445d1818207aa2e7c5d10a5e173a7b5c44d09de10d27b4c4e70162105c2dd829b1ecf1d74369c7430da53d9614082bc9ec715841194f61890213527afc09901ad3d762fd855d0c4d3d6e0588d569eb304c40dc4f578a5e17827aacd7b0ca635f27a9c44b088632d27a8c0b114d93d0e18281788da33d0c3684e439c7a194c7214f4f826205fa7a6c17506193d2e04c80fe9e93026407d464b8132036a323c6470a6e192a7a1c7590ecd05860b08f4284ab160412a4f478bb2060a7a2c44303051dbe1bc84ed09de0e92374c76f06a61bb43744f4389f207a27a0c5110a513cfe04c80d89e7b083c142801a9e770c5c11d4f39801e150a79bc57107530dcc1d44e578ca6395a79ac2e506ad3cce01a817a8d871b0c490860d12391b0e307861312a51a4636187530d211d8e3b187650e093cc6006801301f91d5e22588e68e9f11d43ad87098e9e1c223a6c5730b311a0e3ab86830e4e1472342c6850e993cbe26e865887130dc41c446f38ea21bca796c04b01111b861ae865a8bfb17f426a46c78d8e1d4437040df826205ea06ec0dd000a037a795c4f5071e10b2738c367031607d235cc61d0c2e150a25fc6370cd1105e1b085bb0cbd104620884bf082d060e27385b51ce105f625087130d7102460be80070305023e0488003011d3ca601a839e9e4f11ac00c800d096612c42bf83b48cf71a4433cc0010cf619e2792c09d0836036a1dcc05907713c8e28f8f218cde3c7e733872487730dec256857f077112161ec859e88ff11fc24284d49e3b08342bc827304a13c6e2a885989e330bb41ab4f179c0e38263288e089e2b0b941944e459c7a19447224f139afe3c463288d7a9e1f118c26a4f0d8ab2109c1d24f0b8ac200dc1d046f18e461bc2784c7530d853c1e2bb8ef49e0b04cc1ab4f0380660c1c0bf4f0185820d5a1d9c37b07653bd61bd83b48d7f0dec780462d8606157c2ff862c8d1b1afc28f868d0e611ad677a86b48b4b16942ef4f018b060ed277fc58104a53bf609b81b69df704c40db4ef9889a14a277bc4f303d53bd63b287249de705cc0b0801a9de305740b6801a9cbf13e472f4eef89ea123a776c37b07713bae76c851e9dd30dec2c183b89dcf08342c182549dcb13bc226842c8a93118c24a45478a8e15242fb46a38e761a8a771c5fb0c493b86277842c9dbf160c129470f8eca1c3a76ec69f0e4d3b6e3ac86d09db339b43934ed78e1e1d943aa47158e5e1c52389c6850e253b5627e81ea9da71bc439186c49da313ec2194e6589fa3992767c4ff03d515062268541193a040c6058ecd8bb2375a765c60f06ba1972764cebd0be53b1e2ba85969d3b18e46f549d38a5a19122a0ce9d0ce6113427782d505a2167c2a08dd31d8e162c1a18a651d2a274a763ca1716d22dac59281eb0b6e10946ea45a18ca6374a2a0cec71bae15046ec8c450c1e327a2a0c59f1d92189c29d85410b9608b42d04ec98b3e157c2ab85a19ba637546d285e904ce2da22cfc59f0a5a1682763cec31d8a189c6ec8c450c1e0cfc5b54ec58a6e14ec2ef4ec38a5a14bc2ef4ec18d621d7a75fc57b0c893a7622686731d3a0d8c64f468f8ec6162c347873d0be93a762268673193a10dc16a82d116ca162c64f8e9d17821d5c2db86830e7e17da75ec7630eca1cf275dc2d115551d0674d85b70eba17cc344c6890e813a6e1af8e9a9d7319b475bce670ea93ad63b38e6d1d4f0d6c753432f865e3ace1aa82ce9d6303440f54eaf841e08441ab4ead87ee1352755c5c70ccd3aa62c585f49d4f13ac307865c8d571a2434e81148d3f1d64355468b8d161a7a36fc7590dbd3a961be837f09a93a8e22e84789d4311742504e6f9cde17da74fc5b705353a7664f8bc11d3713ac2db865e9d330b94141c28306ad3a5e27581de9d2b059c0f44e9389d61972748c16f03ad3a3e0cf81fc9d1b15442cb4e8b8aba0e8a744c7510d8d179605381148bc717646b641038bc614d42f241018202002c0814e878bb218e43354e8580e23a0e0d181d49d0319bc73fc2bd1cfb1dac36dc7430db539ee2ec8e798a1a19ba73bc2bd0e7a1b5e3b286d69ceb04c400d4e7388c61242738c5f30cbe39be39f8e6d8eb21d5a735c7650d6939a63b686bd8e5e1af2733c7650ec5399606a81ea8d631a2c3584e63815a078408a869b8d561d6434d4e618a7614bc27f81e91cbe199c0b3862a9cbf05a40f44e5d810a075a291c3f50855148629184bb0a41) (ReplayFast.packedGroup 6 0x42ae22884ef0a5142a62ec866ea14f0b9418650a58c62061419650a384820c9a850c50d20b1413e827840ca13f13cc77b81e9005a02fc0ac801a827b119c09e470d8d661c3284ec6370cd9411e2799046a137162c2fb509980e2075284bce6f0cb1425610f830aa127118c258509181923b3a847c6090619423631b863918e9422e7588430a11305bc18650878bb23b22842c5b50cb1420e306860f188d42062718ecaa0ff39b430686589d933b24337507d8dfa104a83dc5111d1d41e636d82b8a0ef0db41b78abea0eb0dbc33690739cd207da838c57f076141be0a581dea0db1d9c7368ecaa0d7029c0f1506989c6183432e50678c1a3a4a832c17503d1418e2dd8a8aa0c33adc32e505f99be16ec5ef44758e1211d282ec4f303d1416e31e866ca0b30da431c866ca0a7414c207505781ea1cda82ac579049d414e38086ae8e2b1c543b650518afe0ed2827c7030ebd41362af822ca0970fec26a50498eba1c042095047819207aa822c0330455410e0c290418c620caa81ecab7016e282a6a8c12905ba0b6c228845320822dfc81e8d50a0830b74229859ea07f15541164d519dee2f7c65b8a79016e354281ec58f193940ee02c83b2a0731a7435d5037839a3d6281ac029045d40ce26584830e590796016818103ca135273ac0511ce940c62b88238a05f3cd4315502d82660bc2815c23301aa02427dbc0511f6e0702814c5550e99409e017822e8acb15842b250258a2607fa811c5ff05e14086019855f060e08c280fc71109394076018839ea037158401b83a4a03304d423750178a7614bc3155013858e404a2b2c03707450ea62b283a89cc700d473146e78e021b9a2a5c2fb0a953c1e02c8f06871315341c446958aee1a522a5c54b043540561fa85aea027048c16f46c784ae167a34ac3d91e6d0d162c18250817319dc34a80b884771b1c1a24045808a0c5411d50118e121c5a807c55f04614036172832aa017132425950098a5a08ba803c16f1ce540160cd813ca0071554117500189da123c7ffc4cf0a513ff62b082309ff700ac1f0808a9ff315841174ff7855208ba7fac02904553fce0268271010d3f7e784821a9f5f013c7d745a980560f8c045443582ce3f7a217c42f099a10d2153c2a70b523f927f8c51d0d0e1c9a7f7c2e506113fb62c082509fd70a2c2a14fe98c6e2782245c48b07493f9e29a85c88b5716ac7f2c09b041d3f8e761874c9fc315cc7e24fdf89fa07a27eec33912493f4615982de9f8b153c2cc4fa5960e062c63f4f91804a3f422c8c4ed091d0ea61d485ed0b2119f6277842a81db19f40764f8d83f225ea7c4c27b0b3d3da60268271011525562ba8f968d2f24ac0c989548cfb1a5c33e4f43891e134c2164eb189a214a239ac271009a1cd274fc0950cf1398e2458e8a8ecb013c1d9475987ee02923a8c0bb00351d0e7628f228e6f14440ff4735859215f412846a38d4600021dbc583076d1cbe26f851c8e5b3a947e245e786be398a2bdc57b0bcd1c8e2b58f908e430d847b4471f86c23a7a2d0c5a11bb11c761bc8f888ddb04cc7a144bf8a1212fa1c6c4fd1d610876101821c8437080c10d423d86e20e32102c20504790eae1b983aa8473081411c46b38dda1aca350c6ed0d411a4e39786928e371cbc39647038e5e1c0a340c7230d011bd639186f480471d0c01147018e861c0237cc7430df11a763a1869c8d0f1d64343467f8eb219fa37ec7590df91b963b286e4812f1d9404b46778ea219da295c7370a551c6639a852a898f1c8426347178e36131a373c71d098d1b9638b84c68d271c7c26346878e32131a1a9c6e706a519fe3728352812f1a4c04b40238d0e008a000c67f000119f633e80008cef19dc00046818d0200027c1c6630aae3e327b1c53b0b95010e0218fa49e6f0dec7c1420b84163d8a794c0471e6d3c361bc8f28851f0de4786420f841e0a3a128c20d04a1093e106824e87f70df41fd4233841608ca118c20b046108b6105822c845f082c117424d841a09321cfc379073d0e961bc83a4876f0dec1db42f184220bc2237c37f08dd08ae105822a9d270d8c74943a186f20e821cec37907390c9602b83249f7b15fc7de42a5841e0a92773c05b1dcd3c2e1bc8f0a9d5713ec7554fdb86aa0ca27ecc63911753f5e00d853904a13f5623184ae9fa7065c00d4fd1824a021a7e7c30506ad3f360278eec9f9705e4375c01301ad1b3637586cc9f93012408f87389e4715ec3214eff8a0a3c8a39cc087000a03fa192c20d064a3bfa2c8c7390b21174627e85d09f8f1c9c383c7590e0d3f162fe84d5027211ba774c05b1dd13d8609a84d48bcf179c3214487890e3d827e1c205056a08e21c5c371071508ee102823a854b16a41524f91840a3e9415a8f9084ab015c106832504a93e762ab8f9c9f8316043214fbf8b4e1352251c4a909453ef61bd8059095a0eda7ddc4f509213ee613d859a876b0dec02783b49f6f004c08246e38eca1b8c1a94f9f8aee3e7a7dac5750b3a14c43224fb38a76190a7d8c02701113ebe1bd857707ba0ed276fc20d1dbd02360e6808c892f009c04344938926132c24b43a386f20e8a7d6c5511f413eae2698fa989a212ba7d3c2c306ad15be102856e885310a420f84d49f3f154c7cf44a3894613527d2c56b07510a9616182a5013e0a3a7d1c1a703a91d4e19083568e67)) (q (ReplayFast.packedGroup 6 0x6f2915c04d1fd948a602682529cd317648da8e691cf1428e0d790a2a44f142485452258a1a39c2911c4e70812197a910c0030499093e1278ee7049a015c25a521f804e0c2290ec1bd24370b9c0988308a32b0b9c185517d8c72300a820c2e522fa46548da85d9243219ac0cf9040a4332ad48bc8b10990f078425d84e50cda18e464352178342074a90ac16f061d330e2218cc2a427088418452118b62198c14b82130615483e5f6917919c546565d080ad22f2076c617813f0c42199c18785b1232946a60428bc6a34318848d44115a3420452906c27f056d482e1588663061d48260b58308a40f16242fb520585120d5a901c1a524030ebc25a5043a302410c0fa51ff8996134c21951fd84260c3a8fdc211238947e632f8ec122d947de26b8e94a3eb0a1c1ab51b58a1a46d27e9c19d1fa547ce024808aa3e316dc1408296a3a7474c61c51c181aa47028f7c13f00ba073a8f6c3570612089479e46ab8d561aea8f5c1d703a6012c04551e985c21b8a8f3c36b03ed4796275836323c2077a8e6c0f9239905c60b8911ea3c7084c18451a381ce0dac8d151e19d823a4a8efc6d30d5d47768ed90f09e933d24001864aa3b707fc04c9150a3b3189418651d782be05c400d51d580c6344a8e9c0e7163547461fb9150a39f0d5418551cd81ee006a8e5c30b061a4726019822ea38f16dc5e951c585ce006a8cec4f5071e467424651c386c213ac8cc8ec10cbd470627e81eca37f057c00d51bd87ea0fdc10751bb83d246ec0f54feb9d5e3fac1ab51bb805a036a8dcc1eb03d200b432551b785d20d5a8dac0e703ed46ce1ab8eaf050e150a8d8cc2701ce2c228a8c1fd03fe014407f43eb810e0faa702d1511c0946be00981bc9f9b0fc47e683e6a35b013412651ab813e083a8d4c38f0925460e27c9182a34f0a1c80a51a59d2604fc3048492a347142c0fb51a181c207fa7fbc02f1fed467e0c9850b03e939be2da84431cde43aa8cec4d30855466e0ba80d503d943ae2da90eaa33313ac88d51979d3613ac760911aa32b084c14c5193816244ea843c36d210d40ae016902aa067134c819519189b211e21d4c3c3075142a61b690a8a31f140c75050758a1a41d2837c35b20dd46361af9146a30314348c0505b86d2416a8b6c36322d90e260108388a063011c8185037809640da832c4f920c9395e3288e56855f156c1575023860a408a245c55d09153fe601b8ff8876f016c1db420b806e082a8c5c36f1cd6399c286918103ea18c40c284b2a313136c21f851ea28f13a48a3518789be0d6c28e8edd228546160f581b101b5460e0f481eb01323bca8c0c36f0cd9423e1b184eb0d3e39b40ef908f1d2545fe271814d06c6077a8bec16f0c420c328bdc23f064d416e284905aa2f3139488d516b89d245aa8bbc5050a3945d606490f08e5f140c397417d82fa07d20abc095003e055a8b9c50b031a07d28b8c51d1e3e19b28b7c19f064d45b627581e0a2d702bc0f04427805209d48ae42af805e0abc119441d883a109c26a50238266408a245c035091512de2ab84b68e47011c3914f3980223ce28b4ceeb0cbd45860179160a2cf00dc8ae5165834e074a8b1c1cd010d45862ad82af045d457e2a785cca2bb0aac876515b91e602dc48c5159805a035a093c127004a022a8abc025024a03628aac50d03ed454e0018104a2a309746d1514f89d60d8c32f434580b60d12351c50d214239a473841578d46055a8a6c92f117a02dc47b514b8af216628a4c0351ed91a461bc837b07d901ae348806a945323dc51480af177d4476283911ca28f02dc0f051458ab2155c246514389be41ba0d8cecf005a445a0d5c1ab0362006a8a0c37906fa10aa89fc6190c3e150a89ec505216a3c7c28e513b80c6046289cc513036607f289bc5370a5a18aa89ac3f107d215dc776513389be446a898c19f03f144be28981a103f544b628981a103f944ae0d781f8a253137c88d8edd0a39449e26f911b224b3b7428f51238d6a1482890c521022a1cc6350873080cf019c08c511f81a207b288ec1f7053f1ad428e4299853e0d2c14c511b86be02b40f0511984820cb288bc4ff03d144563a38308a227157c119511189fe3a5220bc4db1dd6105a856c50b2159443e2a08454a21b18c4194510b834a0752884c6371d41441e38891059cda419a881c4f31d29440630786131945093e2c0824ea1ff137476550fd85021c8287dc027011543e62c58b6aa1ef014c12650f5816e0a6a879c281046e0ae2861d0c30eb539e61b78e789cf70dac73d50f182ce079a877c43f1d9143b62ad822ea1b713ac2db90db0cbd423e09f908ea1d7139c32f50e98c720b8c374866ca1bf029c86f50e780ae0932872c55b0459438e35e86dca1933adc83441e3a1923b040f150e18826130c28c50df827e079a86ec639157e41dc2ec866aa1b70a043aa875d0dae1b4c34482b9052e09742f850d98c1e1b8286bc4d90a31435611690d38abe156c33350d181963b52867c2d51529433616b8abea1970a0414d50c98b76139c33050c789ce105a862c4c108f1430e3848478a183091419350bf8d021c6284ec509213942f63b09066a1771c54250507d9d9217cc261907d0e7d42e616c8a94a16f1c9473390b58a0a4162859c45d216318dc23c87630cd942be2858e67215b0dbc84e4eb98a160dbc31b8eb920cd) (ReplayFast.packedGroup 6 0x42c60d781a900350c761b4850d23020c740fa50a386aa0a2406b802d24253c3e27a8f0ea087000c07f4f519ea228cc0578bd2a08300140435039800a45427a8c0ad1ea105c627e81709e9b1a7c88d482b8bf6274c31247eb8e2a127233bc46b09a9017e33b805f0cea13fc11381071d2a445c76781b11d5e057c16f87eb05ca428c1ab809b041e14f400d47eb93c60cec640467796121fac9178676904f08d419346778fd6089c92a828106da2c6c8e9867720ea18e492547eb80be19d427f8e95044e041c413882b24da300c17287eb06ae445c76781b102be026c16f8241003517463108f4c871b13f41c685d1237e07a2817c609027e3a8a813cc8d204e0c2274ec6a3190139fe286836f1cd6399c8214c8d8612157c186466186c20a6c7b38660990f0c2c2ad91ca97430d848344829814e3b52412c4d109611ab68de83568cef039c87145e9a072044202fc05f14ed1286013817a80bf017c61385e906be02b414084a10d5a19da36ec76d0d7a45ca36cc23506511b0636e865e89430d7c35486cf03b6128414a467786be0c2c1868213027e19da356c2e106da1b8a33bd24903b5128609f91fc88570124043405f94ee1b6431084a10c1210ac02f45df8bb20db473f90a8857b0db42ec82bc8857089c5ee89e319b6333c2ec836d09ca05348bc827f8d521ab47338709218a19ba02fc6d9191a187c30c86210942182411382f3104a20a44d88ba1185e13940a691790d521ab473387090bbe11e428984c1085608040708c3900be09fc1a7902f22fa19b2215c1b30676300a04bc4f50855017e056835f09ca05348bc86af0d5a1a74369870902220a6c14a8479003a018c02f85b30436131423086c1012e19da5f4c14d21791b6636c8a768dbb12ec33746d98bd218248cc8cdc8ccb144c0d982008bd3089c5ee44a18c12089c08386750c424434896866505be12842f4828117d20db436c927515060af473e84be8db302b41af8281044e3a742ec82bd0db21b7436d869f1db61af43b59041190d3a76674920f0cf6490a5f4c0e12262191c0818cdb1902176474e45e9948a30bc61a8c3906be02b48bc86370d521abc3568e670da61a1484e84bf0caa0d3c2f4829a894328cc5d08be317d22fb4272845d0c6e490c284836d21621da409f87130d0a128432a81850b1246a40e7510d8cea32368f091b105021884113836d191a0b9490f8a0924322c6c35485d91cce1b5c15c866b046a4432646c36d243e282490c8b1b191a2b9a90fd257243e1aa4917920ea36347843108c2f148a45e43548e6b15920dbc8d851e1844e2ad48f08ba08cf71ac43b6406d8cf601b292bd22f150d495655a91e1a45e2fb2871cf7f236a08d48715199a3c24662924d1df0529491692d832aa1c7438c15b5239a4d23fb419552338d520db490fce6b236946c68d89154a41b104c2628478a41711740bec50b02f941f6221836d0bb241f28fac58704f91a6e34d81189e3b139478e51ed89fe3b3c15686669e3b05340ef424ba27e006c12581af24d13a1e10992549cd3068c860422785b2089a646c6a91cce27ce1b28e86931f17646ef45df936230bc5228c35029a3a8a113c2d1044d15f629c853d0bbd089e2be8675044e2cfc4c7836d171e39a454f89f305ca44e47c98357191a2e2c76782a1027e4274510830b0ece18243108707170a139475149f386762d72113c57d0cea041c11391ed13e60b9478e9248a3db48e490f804b06aa497c0438225004e482a646c35705420c224f9c33906862722113c57d020e27cc17282272466497492c422785ca041c1949269243e341c11392468fd73dfc564457d820e15f489687eb167e2e3c5c5924306da176431b876b0db6040c6f5864705ca44c48b780e1046a0afa3f5d12d06721fac6018c8d1912191c2ec8637020637aa3f5c2e51e3a45ba2bed2452496495c172920d0fd62b2458d91ed0bb2162c92e8ddf0afa47d42f051ed85ca49a40d1819923d94836172836f1efe08d461380e7236a1aec1ab86db2419497692e8f94a48b0c4419c9244a4ef002c1264f7f8a1a0dbc172832924d218c40c28f7ea47f15d491f8644a4eb2a1c2ec8a44a4e702bc0ee527186c645aa937c63720e93a5e1b18e96a4db2b2435189b09efb0dbc2868f7d1cf149ae31b8c88a4d30b9419352678886104a8fcc36309d647e291ac0a7246949960fe805103fd498e043925f004e079a930c7551cce416a7a5cf4b03f1497e0128086a337012c0db4227844e3e8267cc4f9233533d667a826719f14976113855106153c761728f1d065607e492dc58100a6094278ec2e5033e06bc90f8f1d24b336847b85257967e2e3c9178a9ea4ab04fc18450bd86c63a5c35990bca4a701247a549f393e6492e9258c0293e727cc19b89b0a4a33e14025808693e70d9419b89f31cd225fa927c46f09a94936285836f20b6064c7be524b991a48bc57352499a0e368615083569a0f341c132825f1b41341e68382591a09491e923826104be3442923cdaf04d6341a922cb3f171e2d7454f83651cd1490e1b6909ca48337546eb85e91ba548fe2988598a47b194c6ef523b86020d5a91cc1f90e73012439c521f8096487c043523784ce368291ac6b122d948ce7f9921f844a487a918d08f0ecd48be1b58e688e8b012c0de46a18d421d128f6c35723da05ac79e522d800e))) (q (q (ReplayFast.packedGroup 6 0xbbe177846ca63f00746d150b38a1242ca874c36921d145a626e91689e431414790851ca63b34a41e48d36a6370c2c7318308a6330d8432e4fd786be0782106c20d1fad40160ad90048f931f2430687d4a62f15741d2531581ce4b2a989cec1218d4c4602b8f58a3cf039c8f3530f8916473a986c00b0006035a183c4ff222e0c1c333530b864a12ba984c4db09b22dba146c28d0b5d4c1e009800701b54c162058d4c826b04d40bd530389fe199a980c09f06ad4bfe00382e702c6438a467d13d119d4bf61e68e18a5f7475c0f452f7a5ee387c1e08e2ea5f34bdc69483bf1a594bde1e383cd1c294bd626d84d9183140162359004a5e7136c26c893ca5e3069c934439d9e160e74786855d061d4bbe27f8ecf01324612976cee306154bae2a8855506154ba62a983a2a5cf3b6432e52e589be136c26c8a68a5c7137c26c8a1ca5c344f445d524fa27e199a8b8c50522e10ba617382e9249d1d1e3a3830ea5bf123c248862307414b761b5829e9cbb05bc72e52db815e27e2063c0c7003540161739004a5ab3c2c96a52d989ba136c4a152d782de05dc04352d5891e0c1c24652d38c361242540c4dd09be136454052d19ba609846d652cf8d3e46326a1ce291c7a0f1c6984cf189160c2a087c10f19e235340848d0c99e3042c0868cf0821f359c6a1810f19e50a7e283829f03e937b605880ad140509a69678ded04ba09a46904ded9a36098c6f652cf9bea34dc12d8e0680a701440299268a38b3abc8e28356a59b14dc29686248d6b147c35a81f6a5970dac88e51d989ba136c26c8cc0861b0c342fd8c8d991a4762964c71b0a414b1e281849ca35f002c8d7462b8a7e14cc31546d1a1961b448545147816e16e48a352c59cf216e48ccd1990ed543ce2ec90f2a1b70a0415c4f578bb20d7c86d45738e9a15cc7ab52c3a1523adc87552c19d6e197a171c2e325354afe0d192bd848a0cb295dcf6f208a079a951c3211e014a5e951929718dd4a8e30792a281f713e40f5400f801e03ec2a152b980a206e2958c55b0465410619192b099f718540a98cfa81fb012482080fca087001482152b7800a000c07e52b584761d12959c029010d35ce12c8da281f73ce400b80fa99eb33d41358d72a56304dc957c60305e14ab622b8d56a53f445c0ac929f226146b612691ad00ae073a955c5d9167d4aa627e8165223d4a9e9308e9a8d3702bc34d916a8ce30da433851b586da46d253ec14b14f94a9682690e51ede082c8229248a547183463352a1858e44c232dc5b70cb54a7e0d891cca3a313448e8529b85020d6433f465b8c1e196a36ec36f0dba427236cc51509a91aee88b81b102fd0ade35b86bb0cfe1b6c17086d9056d474e8e38ccb17de16e467651c7a3a616d48e351d3a3a62fb200ac4f508664a6c218400f802a003c07d526da4da0d5a1a8c35105c2209c15b529d8026003407f4039873200e294dc38f08b14a662978626a52f184c6724f9986c63e6294ac60508d60bc2949c2ed065111b62368606a52344b432346718a1219c253ec14f14f94a3e1ae90eaa51b3ff47609080a4bb0d44170925ca517309c2ec8cdaa513009406c52878b6a41f2125c4eb04954a16733909ca507373c17d8da2a503115c6a6461181c241d2305c6510bed14ae30586110a55477e22e8476a28f432c8ef9146a4ff17ec89b86449f9700b47e5526d88ce1194178525d8652491611a82b885eb0d4417a8294a2df44c40cf924522dd48662aa8230857f0b047ed42bb857e0d3c15d52059d4e467e75b909ca14715442cc85370c4d35ce1328d728497092c753502788b2368a7fec35b09ca054c0ef4f99a4e23b048754f7f86ce467a7a8c52d0c4d3556275906d2141352634f81de806f00dc7fe47b38aa2189a125c75f0d6241ba11dc007001a021a113c3db0961017e02f82d5044e19d411d805f240a445c17284ff10020d5c144815f1f323abc0d891111e0249a417283290f6644fc00d824b0aea012c9238f7f153d08ee02f82d50476041c113805f0cea48141728d4909f6200433182e509f6200431090271d5e3e641ab8f0105860ca49349275000e000c9368641037207fc268843108660e4422c4d4980be4814083822705ca409c92e423b80be0b5411d8675044e481417284fb1002017c780832924d2069c90c8955248e2df211dd205020e089c02f82e5204e070c18882b305e63d441ab8f01058a0b0c9348d491aaa350c90c80410ada33c4102825f0475409e8519026a4fb00bc0168308a4bb089c0838f5124b949ae31c926aa4bb115c92e8d4ca40b017c16a8c8106722df2813d205204d48b692d922d01b549ee001817aa4f30d1c3364801990e199a3d9c7b30686200293ac0df21c549b6004913f22b30c34019830aa04f4564813525d9ea6336a92dc00b0006036a92cc4e5199d482600b800901ad428e85183568443088490452578a1a0dbc0fa52558c42492e27b8666a2ab0dbc8aa4eef873205dc777524989ea10cc2698494a43f00ac2175219839a484e87180290611483e29b8598a3fb3c048b751e181be49a28e9c5bb199146fe14480c10eb119862db8660a363118c8d4c38f1ddd08a6114830e8c93160432451998d1217c28bec3610b6e1c7c886cf670cb541ce73c836f0a1a41ca871c309191a08ba338c63d0ce1431623184f5071e123285ec5350b95) (ReplayFast.packedGroup 6 0x167440493730a7214cc1bd8379209d010e404857d00860fac41b8dcc808716743fe880907760ff42be853306f600241bc8db91b8237340218da305ba08ba021c3890dde1bcc021811d1acd20de16a92229013215441b88828ffb0df41bc842d10ce10ba3d4c65f229e0d843de459d8c4e21d498987a9262614e429987fd0b3a1ff413d837910b6214470d837b1c564c4c69982dd07822022428c53d22be1ff629e85330b9a216c989837b06f238ac70d8e47077e20241bd8e2b06f2386c1df853300320044004801705ae0b74106822f1c0a1ff2404c8511012002400b80db1eb61e1242dd3872626220c42d5387a62620da42dc80910a216e442d531386f24c4c1bd83e6a6270de41bd931307d14e16282912890bf16e484340cd819a10b23d8ceb7218d1ea642f843910a912e61bd837f0f521ec428981b309714e0e07a81fea5834b0473c4407880e10146a9524986fa0de492448678a7a14cc43385cc912f1f440418896a6870df41bc934287d714e4299837b002200241bc83eaa60b36e49828dcaa65b4cb429048458c7221129c0c36f1e414d569aa86f687d716641f5514786be451a8d2c37b06f246929b9c53d0a660df41bc9209085a10bc433c4fb0b951e263c4879d0882219a924c4fd26e546968d283e890fb21f43ce51a58a7214cc1bd8379234a0f9a3c4c43f0f11220e441837b06f236e49248dc0a6ff1ef49a587d4a6fb21e4225878ca1c70b9487148178e021caa3d0c7a12266205a967d2cf0e4d1fce3f987ba90331efc2368818a6f7141c3f2451b8a363b7423647f381061fca9bcc28122f94dde27293758c263a8a8c2c01723091c367fe870d08f14dce065842ca6e3095c29c85330022002416b825105b616641178268a6df0de41bf862109ee12529b6c3c11a213ad631b8eb523014dae04081d6a6d33b74290478988961e229b3c36d1e414d66220851e9d833c7c28c46278c4e3b029a0c5390a661662424c2371091469604285989d830dec1bc8ec107d24694989c5330a7209ec2cc528d8a1e12ba8d2d1a506f20dec31383e6a4471764410487d8fde039c416480b90fa202c43385bb1029202e2da85b71015469643188549113143c258486390c60de48d28889251a09ec911528da34a218c13d83791112218c1dd928d25ed4be626481e8808b15b402252f78c4e11628d2c00900220eec431808b06f60de48d2928d1c2a38bc09583c91c514a360959223a4463864924c3bf1c79488e1e183bd1c3d46961dd85390a6616728a0cfc708ed218e1bc837b2282218c97b514186f20dec1dd85390a664be42cb8d36a0a718346f3504f87d24dac1f34ec190aa189c1bd886326b13a9629384d481070de46dd808310c622241df8dd291130dec6e1488386f60de44418db7078636f2441c3bd07923712436c14d1b05218e1dd88378a7214cc2cb482f9d823a5a2e4d313231911ce41792708817081c104867e84f313ac827914e8107102c43a808310aa09e42298dc684f320dc42a827908e6172443148378a7e195c23985330c4a18346ec45c98f263e64444447388164d0443a440b81061484205885f0b920de4393869f1cda11cc74b916d1d26453c09f80a70c1216c4924886c8817172441b87270d3e39b48b6840b229d20de0418520905f02bc82945c9810617243cbc6570ce917262e486278a4a149c75245c986f236e213cc44d2281020e42a91a5086e0de41bd83e707d2076432b85390a660064004853f0b32021404182790b921e5c02f88370c4e05e494684931105172621b81d90cae14f42998019001214fc00b934102f6189418791410b9203649118863251a20ba8a0c4ef2281488e9b39222906f1e5c02f8836a4470de49118dbf881236fa911c3791a95469621b83790a0a4da4393869f1cda4694911916d1d26453c05385b1085e1834431536b81061662438c50310e14da6275851ca4470d8c34f8e6d244645b28d2c69f1cda469474b5367880e10148fc4ec19d82453a239c69f1cda3a5c2398e92a6830de41bf84ed2682123c9b2c609027e47929a0c37906fe4d028a0c37d06f2450421685b126c7029c8fc536187ca167a9afc52d0a6a17329aec62121114d6e1b085b709ba197a948d07b25214d666e98dc70786370a655c58f0b122a825b3ccab171e16245b34cab8b16163c65551638096458a9abc5d919394d5636682048c97047432553538c6e3002422c63710894d462968642a69f1594226901a8abb15747395169887e16d48b4534da69a256c2dd8940a69b16e42db8942a2ef13648bb4eff8bb23bfa9a5c3610b6e45a29a4c51103f902360258027011912a62549070a68f01240444fb987ca3ee210ec02104394d163b38e6d229d4d0e27a8432a68313b42464d1f84b2347a99fc5070a3e3c7c8c0533d89a613342464be597ca16ec65f533b8a1e424a99cd3391a3a0964691533984ca097c6f75337809a094293dc00d24f54cd62dc8b32a667062c1b3829e9ce713b4739514589d6146476c8e929f7f45147df85c8a6633a5c997cf9b03e942261729088a65b17cc995c6890e554ca62bb83b0a64f3c7c290532589be22fa80ac5bd202918762e1861d0ccd1ba614086e921514c8e281851ca187420430a90c2a6430d6c0ef527386da45c2116c22b045a000c2968252a34313a4939514382de4682236c35b2285)) (q (ReplayFast.packedGroup 6 0x19ba6d4c0ad03b507b627f81ec9ae30d848b44d3388a618ba68bc3e10925225e277908a91071884803487d926221e62238445129521d62258bde90e3193c7294867a69a23e448085b51205218e22b845907be10ca42dc9e5089622a242ac9e5087e275a428c44b1615212635491a0908b0b948604841881e131423b428b8516405241dc18d053d20de07a81f89063184c859482d8aa23b8a08bc731022d20562798ef7102a07a2410c5030ff520663098478902b4d243ff8736902313fc0b9911e901712448a4848c8013144439b800903f91c3627281530e1920260c6920a900f15d43018542900b09ec7f0480380f601cc00d47ff813200b400443b380aa0eca3fecdd11ae2043468b47fb89b214720abce9702ae45b23fcc45d0a06127a3fbc50f1fa91fce0cc81a3018d169e2d3809d07f500260048e748fdf002497d47e5801246ca3ecc009249d1f5600491fa8fa300248e247cd8012475a3e4c00921611f1e0048fd28f87002494f438d80120e323dfc00923991ef60048fea8f7700248c147b58012427a0d5c00903551eb60048ef08f3b002489f479380123bca3c6c0091e791ae600486b88a8700242a1401b8012006a090c12123e51e2626e850522e214741a392e68f0b0b545b2477f88ba1df627190c28ef700ac1cf432b9fda0cac1264777a0a212c23b9cf5f00291d463148f5d091d1cee39d8751175216d45d947518b7616dc62b473b98b22ed42dc8c708b97153c2e54723984a176466b46ffa6ae302a379c5750c851a462028b548c4f44048418c4c8bc7118c24641e386c602dc0f1459b86aa0c222bec2150531031e00480bd018d14fe00480c50ea114f6003873a8a73126c6e1451b8406153401090be897303d4898437f85ca39fa1bdc7090dfd010e30684e32165005e2228ec12151004628993828013002416d804280131e3400480430c4e21d47328789001f115c6e340098c4e21d4004800f26fa189c43a850500861eb43e384df0a3649cc89e883110423a64420400980220024313887526f61eec2cd851c8013003c0048639097100260078011001218c41bd837f002e3c544228513095d005e3138875002e112c29087250e4e399c34f88190a67141485444b98c6218dc25c40178c4e21d43da87d1107614148c3401185a2010a007c04305a2005c2be8539002209442f185390a7a14fc299800f0b323c4443e8821245e1f922f1c631225a1ddc422457d85b2010a106c44b00330db477f40178afa010c1688009808600640088009002e0b64106457d8d22178c02182d10afa1bca2f1c5390a7e44b4321457d80860b4429e85390a6614fc00787730e4615f42f1477381ce1f92391d0750fdd1bce3138875105a1efc3ec844b09be4cfa348c0430a7214cc16c82d10b321a443fc882d0b16378a348c5390a66010c168857d0a7a14fc348800f1b6a37ac15a8d708d23189c43a85390a66010c16c85990d22112c3bb86f30b161df2379c57d0bb2396a348c04305b2200c3488777109236d2348c04305a214f429c85330a7e003c43e8d708b371c94735804305a21e343f291b510410de6282935884b73b0485a404386f21f1c313887504b6166c3d6804309be1a44393869f08da1bcc3bf877b06be077c78e813f26de1e4a379c62710ea137c34887270d3e446c4084083827e077a021c62710ea0de42cd9209008610dc28280830f7a1f5426e83610a3e1c9c73686f3218e19742d887c326861f22348c043086e189c29088748c9b0d7c78e437980861ffc1bc81291d9d0de63ff84ff06f24612315c36f22e50de6008825b21a20024315808700864d04431869106f118ae868864d0e461a4412b8011002e0b5407f82710c551c8e02190d125ed0de61bc87848c9b095c008801705aa03fc139862b90c615f41bd837d9bae370c6b487231b590de608392f684bb3d34393425b86f244b400485330ee608bc02184370c4e21d429c80110a7e096c070913104a61934422877d1b5209646da425b86f244b400485330ee608bc2cd8043086e189c43a85390a7e0df4321862b0eee21146d48db50efa096c12e8d171f72378a3bec7fb216e14823bbc19f065918ae29c80112542094a1bed12d0a72004429f801701fe44c432688451ae10de63b9859b0086189c31585390a66166443a84370eee48241be83790b42198c76884568eef1fcc44b850701064dfa3b9c7730c571ffc72f859b0086002400b8ecf09fe444406d84250c56199a3b9c59b002e14f416a820f008610dc31388750a7214fc3bb912d06ae190c43882e10ee61e743df877d0fa11e7626f87f68efb15f41b68eff0bb2137c6f586370f991dce3bd87730efa1e743d4c35f0dd30db437447778ffa1eec3d4877706d61df23ffc6270ce91ff63dd87a90efa3bfc3ce47a19dd63b2a041c4df010644943d047a98f521fde282851f0e4a1c9c733869f2266205485488068f77137c99287a98f7e1f4491787ba8de71a7c73687a90f421f522cec5072251166e16e8043086e189c43a837d06f204ac16b81290b364dc440187f70ff2141484385b10b723b443ff459b80220064004801705ae0834021812b0a6608bc21b862710ea14f429c85cb0b3a09a499c859b089e202a2cec8030fee20143fc85b707d71414843404380864694404404390f21674313887500860fac924937c87d7) (ReplayFast.packedGroup 6 0x1ee2373d22308e711cc349c6930dce1c423b8c5890ca91b9e1b991a50fc511ce3499349030a1b9c27584728e230ddc1b983750a12457a373c5090e211a4e13c886e881b13841bdc40f06f611da13cc40d102a19cc4278279208e1a4a13cc40d09e6143c294884f07fa09e422a440d8f06213c206888708e6352c3e244738ce621ea206c279109e0ff48b987c10ce61e0c239840d1a961e7c3738f9f0a1a1eda206c84f0f0619cc1fe87c106e209e48b9847306ee0dd43b887d325423e7c20687a30df644b4372850d0fbd11ce3cd88950f9e0dc41ba84728f07213c13c87831e86221a3c1c84f04f21e0c21e88528f07213c13c87830f351b9e1b8837706ea02bc373484f909e21da7cfc37106e6070c905484f8a1e213c7cf929e909f09e44278f9f8b120dc41b98f9e8f6f1edc973d12d0fe14a862da86730fa5221e6a88f7b0ce6221c44a92490f9d1f0633987c10fa613a4434471186ee0dcc388529f89de15042944db99cda1a7c74b8db91d2549762878f8aa49f1eb400d8399091d48d63108eaa8d2721ec3f184e706ee0dd428686930ebe431c407522d896215fc79b474f86e20ddc84086150e9d482e0328d0f1b7646cc6e1517384f2214a80fd173203d1fae18887eaa413191c6ed5011a02211da7cfcdbb1ba63e7c6e151b38056013c04447838876110c3c14f438876214a6a5c37106ea46ca3efc37106ea1f7c3f087b9087646ca386c6130e191fae3238d4a8f230ddc1b98637213a14243f54787871e3d0c304919d267a16c49b18f2a8e2f1a1c90442798ce609e4905879f245a0dc41ba8791086e113438b91b30f0d1e4691a867304f2482c3cf8511245a18bc9248790a41719cc43d922d246a1444229862f249221aa388d1730e22127a8d0d0c70b761d743808414898f1a7c9384279a34219cc9058279098e1fc42888ef884f319cc8d0920b098e21a444a844304f1482e916920b249313ac1b8837720ce18343a7520ba46a14443178ef910c2482c4435235898e1f8a916c4c70fc6488e40a87c4a4170dc41ba8443236547ee3878704a343131c21b844d0ce609e61b8837510f6217443b87e30b6a205413c87c48e2f114c3cd46e78dce103a263c67310f6143438b91fb09e6131c8d0886e898f143c7bc8ef9086e114c26351fba3f61f128d0c373234a4682904c767213947ee1bb837509d61b9434386a90d6e3a5c92b837106e607146dd8dc307ae343a8d0c37706ea142c3438711234147c62798528898f21741b8837706ea139c37286fb081e029c77b84c69df313bc77c51d78102074238bc87b0f56469c38b51cd89ce217238bc7170a1a473422684531cbe131e26387c189d6139c3e044c786ee0dd426386b310ba1e2c93887c4a39b3dec43747178e2e21aa8e2c5b5229d1c5e2868716a36716d413c51a5a34a458a8afc68722bd1c5e2718716a34f142c1bb83730c6e12748d2c7130ed242b238bc37106ee0dd4306847588ea1c5a8d0c37706e6063424f515f8e22457a23dc47b097a11f28cccc2901ce2c2a30dc61b0a85461629087312275460e5b88b2d0b722e32702c3791dba38128b9c37506ee1a1a8b1c4bd0976457e31b849c9e8713d48f28e93027e1d7c91a8f42a29316f42a1513f8b82343a88fc5f51d7a39e26dfc53f03d5101e6df8406a203056429f456f84b215ba836c4dd20da42d2879c5050a3d430e0cf9131039e03bc07987ac86f3136c1bc50bf85120292360c73d0e7e399c73686c09e53011c9aa8f28a16f112c8934eaf8236497a3ffceaf0ffd200e75788028fe73abc3f940099d5e002240aceaf102914fe757853e818f3abc06347ef9d5e1fba3ecceaf0fb11f3675787cc8f933abc3e447c79d5e1f1a3e1ceaf0f850e36757838c8f7f3abc3df47bb9d5e1eea0d5ceaf03551eb675787ac8f3b3abc3ce47939d5e1e4a3daceaf0f691c76757871c8d733abc35c45439d5e150a00dceaf003542c626481fc9d030db474050a589e63de26a5c63b1bb50af614082bc880f101c6a54dbfa60a101c6df509f88964d2a845c6391bb53bae26e8eeb2101420e31b8ddaa0c34184856504f9cd6399c92b90a5230140ce0e48d0e89273fe40198492a00f3b7c9854feb89f6199a7f0c31f06ad03b602c8eec812b00fc04a80ec9fa74be40fe44b78cc612da7dcc53b0b99025e22680969eb7001c00181bc9eaf02040ea4f3d86da3d5a0f1c4e903c53c460a99376900f133c81942118422201a30ec02722c5178e27685e28b8309ec9b045a789f6187210ec54d043907ce28681f2884310842d343518b82469a1a6c34d06a139d61a6925c8cb746bc916436586ca43ca1a4c3590cb50bd61a482f490230d848f842ef89b22de426f8a1b1cea3c4479e84d70c3a204475784bb16fe112c29087251cd6399c73891b516ae2cec8aa92571cf2460407081850ba618c48df828b065e0914123801b0d720bbc2a1460785da181a7a6c44708962da279ec4db16d93c4626f8a1b1e22397c4c54f1189b22de277fc44b1de7148485787249de305a48e04e9988962dfa73ac4dd1701396e233848e83330bac0cc83269c57141c8da844b0d19386e28291249c0b0d6c8b546aba36a039c3554de59bca37342f78dde9bd7466473c4db98c1236e26f1c30b26ca0c22236c69f08d937462838e709b83141c26e851c9b7304fc7394db58a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bae37581b88fdb20fc4a382d10fd920fe4a38a750cea20fc411c1010e46040c4118b06907f144439b934922a2001404f91af02061c8c79a8f6d1b0e052c62e48338b6a499a40bd1e71ce23002203c4072609131e8da922f0d6e131c662480f986e3e6460d434b8bb2060e2da8443030617cc1a583471ced1a8640786750d42205c16a834316f5205e7328ef7014e251c4198b19158e2acc1b085b721961b4436984bb0eba197a246c3df09191a8633a8817128e3bdc0538cd70d42110c65946a1996616d416a8b7b00c6426c3508118906b018c2c58d10902f3bdc0538947102e20ce08081030e46208e6b6881f81ce309240bcb1915fa2b1c273928690270f9c2bf8fcc901f205433a47f989d641ba37dc6fb19111fc63148dd88fdb29d43f4ccd7232e2f6a3f3d12717b51f8e225844119891f861ae91688fbb1f742258bea8fbf2dec10a8c5c8fbb2e7c00c8bea8fb7399c8c086311cd6495c0c2832d048a39fc17580d08faf112c66b47d3958e083458c42b786de46d4073828120ea18c415b47cf8c722b923e5c2e523f91f1630690968f830b948b747b9a1ee093402b81f88f6f46fc00d47afa01a4c4478a47ab8e6e07f40cb87be8f4b16dc368479fa22e1ffc767479b843e0b946f14795a5921d7a3c5ce6d06911dd609b87748f0741a476c87fa8eeb015c0de474f807e03a405cc69f1cda03241b184eb1d2e0784875812f003e02e218ec36f1cd6399c18e86e28e230b94847849e845708ac82684928d27495c34991548df7191c84546e5a59e4622349c0c90c1e00fc1258ea723ca1d7c09781510d6206548b68e9f0d49127e35b87672302495c23bc631030a403223ac391226905a627d8430819303243c184df02d109e628982792049080628981ab040111ce2ba841586ee1662206c1a50819103e039840d9d9e034606080d100350dde2a8854f26050dc61408e8081931e0c06484dd02d3141434940c9819221bc1b887830f8a21ec0b483730fc505a61bb90d102d21e2c43b922f103e1eac1a182d505dd0dde42e84db02d10dc606487c50f061414207837709b20dc40b4813f222e4b9a1bbc7c51cbe21aa1b8c37106ee1032207c37106ee223c88b8e5f027e21fc206c4d922821fea1bac2430a850dce28990251d9e445c13cc7ff03f905ce27f84630c4205d4248416986ee0dd42838ff081931f140b982790e2203240b483730f2a09e443284ff04f2397c0f481eb110204fc053840d088622421b9c71110ba05cc38880c90f16140c0b4837106ea110426d83731d9d05a613c887302d210543c591cd10ba140c20781e682d310540b3816904f211cc8e6837706ea140c7f844738e9e220220ac27906e20ddc3cf88691126110428184db082a04fc0b4888b08e611da20ac1e704f2224c26d8503081f11041b8837506e7029c20740c982e6397c0b98711082a032488b81b102b211d4372849f222e04fc1b8837706e611dc382870f258e1f8c88b815903621e9431e883e8dcb445c0ac813f036209e41b8837706e622043f484770f4a1c14423870f0a1218f424e447584f21bec44084e110c9032613c80c909ae12ec8ec8e9508ea224a064c27906e20ddc1b980c9027e05940ac86e50fe2224c44587a508ee212c382870f0c7a4b1a372c0c902b2059409f837106ee1b9423b87050e1e059c13c87750e9f1d3c41a477582ce05640b2813f06e61fe40c2879b0f4607e2372c2791102127e3f387a5108618f424f40c990f6079c05380c910ba203c1b88375234110563888173082a1b9437dc4d909b62182372c1730e22105428586e50e4a1472372c50b06ee0dd43724415882a142c13c837106ee0dd4449888110ca445c270813f20211056285827906e20ddc1ba87751d2a43c48ba84d7014e1b9437d86931026105443247758a161dd423ac279110211d441a47a381e61e8a3d2d1310dce1e8e077801a8f370ddc3f3877d0fb51dd626e86928e2305cc3ba887b0f361374388479b84f2224c13c8435106a1d3c72f88808f231efc0fc474f89c61d3a23ac37106ee0dd4271861508e91dd60b98e5f09fa3a5488b813f0f361c443c891a709b20da41b687748f3709e41b88373110220d4309871122c647ec23d477590861f9c3e1882282e705cc3d544f98dce13e40fc81a91b7d1b9e079912a8d270ddc1ba8ff082e705cc3e2449f8a061b9a0b9c49f0f061a4c0c6818502e607a427c8fd30fcd05ce0c687e3030a06340b9877521a207e43d287bb0f4621820b9c173005a1f9c85881ea8eeb06140c6818f0a061ebc0fc87e70eea1f7427c906502c207ac3ed80a70f6e1f84060801b0f721e6c29047b986ee0dcc392870f258e0cf431891190fad1ede1b8837509b61104207c51d102e103a3d7c7a50f7621aa3d2c05506e6370a3d1c4db0e2110562dd8414893f1e0c3e2850306e60ddc24f87130e52147426d85210f462174868878a8f47112c43b479b8fc243443ba844b0fd91a4e349878384f221ca349c4d90e2111ce7e38518881b0dc41bb8375081909e623982790ce61a4c3c186930ce611cc3d1879b0fa51e8e23984e50e211a4e40a86928f37138c38847838f96492444746e786ee0dcc80f447384f211cc373887f1cbe41943d7834110651b9e23986e70f06469c3f347839cbe41943c8836f0f4a0d043ed44738dce11cc13c87cb234e) (ReplayFast.packedGroup 6 0x3c6423784d50a021054635833f171515be0d190c1257e09141aa82ed0c623c8c30882ce882b445c09f856f1116147c393872b0dfa1c1c34e811900ba1bbc6838f71048e1052377c88b169a2e0c8c186130ff9182e54e833f15b115f615b8425019213fc0f581b11d2a17fc1578673222e05640538e5f060e251c16f860b01a215f2305c07103460904193832d04fa0bb4379457d8dde15f4282856f11161aac3ee851f186e306c395933f0b721a24305457d8fa6136458744258bfe032427f82b703d63a5418389470fda13fc74a81eb014e19cc2be864703620abc37d8ddb0ea6112c3238ddb0ea6445c0ac84ff03d60b5474a8e5f084a44dc8118f010c92162c683840f1d1a374a212d303084a193c6e747eda22e13fc3ebd1bb0f27026c32dc357204640b498185311f7117fe06482b7222e05640d884ff03d63a5472f8307128e02fc00d879305a20b640d191ed055a3e4c15491371cc217fc79c864306ee0cb40268f710cb51e4e06484ff03d619cc0538307128e0b442bec7d70ddd0ade0648673056e15f44f68343171515f64a382b70afa112c4f78343171915f618380c90a0a251c27f81eb014e19cc15b88430f261fb42be80c1102e211c4dd833f1319211e05387db0d321c9408c851f00c60bba40bc4ff0fde0b9479a824521823f6c0c286311f0115f64a38307112a0adc06484ff03d6029c33988432376148404d87270e563cd476d869d0232205c42389ef137626344ec85b90af9211e89d83411699210e32386fb0a0a376c3e787530896211c2904793814e210c377844b163227bc61b8b8d00c6224a15bc2d5019219cc44a84ff03d6029c18389470dde1e4c06087d714ba2b942258beb163231b461b8359056d2b963778ae50d563092572cb19158e2ace2908f1f0a6529763f78f350482083c7ed87e38a7614d432147d78c8e376c3e7885d0ea6112c3554793928e0c1c06486730dde225427f81eb014e46ec3f1809b1e6a15bc3c986ab0fad225616c80c91cca13fc0f58307128e19cc2b782d11087210c37747e38fc61bea210c4210db1224e8da80e70bd1211e392872b1cd6399c34e8119108e42d44e348479ce2018c5ad4843814e196c3f686ab230a26ba40bc99f00c62cb23fecb71165a2e0c058920c8fdb25f41a18a9c8fc714142b78793224646d440b89ae8faf26bc1a08bf88f272bf426d87d28ddf33a461a922f162d196e5c68a9d245e2cf22b7c8470fc633a21c4ce7f0e490abe88982af26050c1e06484ff036207ac4498307103e0e2443480c101a21f1c84c82de8713251c40a8617001d0c1e1839065019206c4449865b0b4e08cc27f81eb018207a43c98161128e205430b83890add185e3eb8cd48adf1fb43df879105aa44ac02580570c8e1ff46838dab062e2d6a1c4c30720ca03240d888930cb6169c11984ff03d603040f4879302c2205422c842508464c0c30b83890f7e1e44895804b00b2015c323902307da376c3de85931a0e19221c4c7230206375a183c0c909fe07ac32d80c1102a0ff40f481b1128e15bc0bf805f0fae371c22c842508460eec18383888adf032427f81eb03d20034098813303f23e9c7a54389902a13fc0f580a700be1fbc01d91211b763694070838903f244ac37780570c8e3a246d6856f1bb5196e44980c909fe07ac40a894725de46ec22b81f90136196c7f08f3510860b541678f732576174c6838b8b171a460c3eb932c912720544a38e6508ae0b44421c84319ad2246226838f07d1223e76d82f49117136426d8cba910f033c00d487f8b66086414c46a7842e08644354001832a1a9c00046018c0204e4237482389be136c53545c58b8a16fc2a147538c72322a324c63916b5096e282825a8c071d4c3018648903f065c0ac8fd28be716e42f947e986b60782064ccd9103e03243f48946901f14c47b1474189de149426a46a180960702263c02b03ad032616880c91046251a064c675098e207c4a385110d42335c77c872301921d045ed46a18d4219d426385111df241ec39b881f128e0b64443887f101e322c19a8c6c90ff41ec28884ef22a2028404f926d09a9203e43f8e930eaa1d747338689101e300419a8bf8901f176440789f31d52112463a488785b2144477c84ef0e6e221c748903923e5221e8a880a1013e0ba41ab480f97062d6c8338eb713e5131e40f89471116221c40784431836131c57e488b8cea1a844a3907b111630dc6628c8b21fa2fac16c83391719222e40f894706c61c8c7a28cb2910f30dc2638b18901f0d8c443922f101d221e5638f4715f9207e33a86a1103e29d488182d518ba0cfc5bd48818bb2447a40fc675110229d433a86a11cbe440c31491031cbe21fc4a38101103e040c3918d809103205453a487f8c1e1834632487b9ece1c7a429ce8f10a644c243bc0d11da921ce75b908090df1124903486b8d021c62434c4fd1daa4aa40f480c102b21f1c3c848658c722ee240fc81f160d21865218a5d046e287a42ec63926a5214e26491b8909f48cc938468d8a0e1a348da484b82ce074a423c44b1985210e7a987ed82061fb241fc165019e079a3f6c7231b991a863508cd88193112464c4095819202520abc0c902ad146e064851a80db0324036452b819214aa000c0c900011c6606487188e670324399468181921a0233cc0c90cf11a864f086a10fd9)) (q (ReplayFast.packedGroup 6 0x209440b87250e4e39ac7338edb0dfa3ddc78f8f811b993c7e8cc8f1e9f032b0c2ea85d724ae45548c080e3173600fc0c384118c6602c42dc82990a3610427bbc019236a2c2a794c373022e1484393869f1e521c9c34f84db003229e48c68bde931b371c4c68e9f0a421c947358f7705b604ac0948ecf1a9e40cc92b903c9eef040c29087270d3e0b6c0948ecf1bae1764794ca3f231a2e6a4c6c98d1b8d3abe2d683569d3f136c74f89aa94bb10fc22088ae931b048c812483389ce20ca43eca5d10f91f9e3f3898c881b066c20645718ae23ca23f5c4990fd5025e1c780969d03045c20a48f987ae46ca024c0491d5d21ae0708e80870f045c47c4385870e0e144354ed1825e0252143c285050e0fea20bc417218e16ec26190489d3f00644f24e4d92961764485428d87f20a320f6c233006600bc0f644958c42125208bc2d1022d378e2bb84ae840343dc1004dad9cae393208bc11718ba39946d64dc580560e926d6c505264a147448587251cce14cc4a54d818b8a123c0434c7b89b632ea100c66524ee080263ac5d926cd218e2228018904b242c00c894a8fbb256c73d88da8e6b18fc949437786ee165a38ecf7709691a0685a89c2890b0394071868086a344f45af411785a2045a12ac2471f0105a63098b14822f045c8968f9f02d20b6428b86751b0244b408084570e6a3aac12a81d503a60f6c0399021096a3fb46d7425588ae069c0d2819b049e1f7403d8484849b1eb40eb411782d23e7c16c8517022e095408087390a26499489c824d090a19d212ac457204a2094081867506a2218c1a282550e3a01347f684b48e3b3aac25a85811f5a1c7212ac3450b8e31d412a80d3072247fc7d48ed090c7115c755848507ca31ec6d78003009649a480748258cea093c22b85c7090a0f841ed83e524a236bc15491ff104a3b42242c45709f63aac2e38d07248e0aa424288631f5a3eaa08bc1690a2e115c732843705b23a7c0708101253a410c289915101423c3c0bd8521022e1c9473381bf1fb531ee1f292b31b5d2b966d692d104be44fa39ac4fb1d56171c1ec83df1f5a480c7d584b50866066c57242aba27a2d620b4c2d90a2e1cd40808513225a1ce48a891db2272028487b8dc51bc6341c63d82ab02d219d26e2ce991b8d36760e48d9c8e6b3e7c16c8f9b1b8a1cd27c7c4c91f1d371622590251f3e214461487e70a0e46d41a1833f1cd6216c630872518d61fec66847359ace40948cc8dc50e6a37342ec834306720cfc4d58bfd17ee01cc0d38d73a01a3fb493447358e6a35ca6e2c10f1a1a0aa46e24f9b85b23a7e8128d819b023e9c7328e9e9b033a646c04e9f89b60bbc54b41dd9f3607726d5c3ef07d2154c3a64d739d3e40a46b94c7b8882112c4ed833718f535ce6b98daa9fcf406c9874fdb932214cc4c349d38a62274a7dcd13d17f90806332922104013e9e26f82ef13ed2d4e85a8b529f3f145c22c8a5d1b8d3e06320832c9eef11a43224f7388c6123c2e280888d730a14052448f8056009c24745c58096013c84945af89ee171433385af0d713d9e8c089728c0f11a43034f6384aa12c27a5c441189d3d1e35f90510659181e31f86068ea31d442484f4581ce30aa7a1c35719d24abc2594f3983ae122c1f64d1f9b46099468f4daf9b5e098491b4daf9b4e09646d74f2f80564c5a791cda304ce09647014f1fa2aa2b2a74fcdc904c236aa744c1bf1a1d39de687825f1b5939862968fe69bc7343412f8daa9b8b09946d14d819a161a3459d49dd89ba136c4ee4d4b81ce25ea685ca8f00322a82067c463019d33a694a835688430a142104cd58896110460f4cc389be449478e4cbb887e0062441c4f7110532261f3802b07dd31d60da81ad0fb931ae0b791b098cb3e1406f4c5d8a2e115c4c68dc6986b058c8d44bf988c612bc02c8f8a977342d463e4b8b8aee12d21f5c44b07d52dee26c8a7296b713ec3ec4b17962e3ff259ec13f23612c5e34f87270ff52c3e2258c6095cb034c3ee4ad98342144c9168f7694bb21e42258c9c93db27b452e83bf26d929766e283cd1a1527b66db8dbd078e34224ddc03503011f763ee80c3003526364a5843f127522560288efa91170ad46d646b58a0e1ad2036c0e7184500f66d18203007a4c7c03645bf8b7e221e80b9302908f02841fd4843836a06b400d48178a421474220850715f11ff6265900a8e3b1c741f647dd8fba006a3f6d219006e0fb208bc1170a4111e630684788fcf112c2208cb68e63148439881188fbb1e343ac47d38bb232da384c0bf0c17069430546fb817e221a067c4cb08d607ac0f480cf02fd1bce1fd853b0a6a1912377c44113ad1a3e932878c8c2f136426d8afa8c23069c806460b8336006a2ffc43f09b618342da8f2f0eb61d743af87090e021c6c28c84c30982104c86f91908afb066c0ac81d28adf006c401910a884b14cc4f24421817e029426681ea882b03243398cd5082a0abc4a38a7519ae112c28287e6882b0b440648673055e251c66a867305b2105430b850509be147c392872b1cce1a24391866f0cd20db432885f5186d10565428a43143e1764299844b0d1d0c1e299844b264d0ade0d190c1257e0bb4321846f226e108498142af928e032418382b71cbe13fc74a81eb0ce617fc212857d05aa06c4157911702b2029c27f860b0ade034400d809b013a) (ReplayFast.packedGroup 6 0x145c23b80fb0d771f9c007447782c2221c0b084770d764c8c3928e670a663f6c0b082d105b20d0c59c46bb8d76221e26f8a668d774c8c39287271cce1a7c29986bb05ca0b7416b82db107628f45cc864d183120ee27b862110011aee16b8bf488ef29bc39787251cce141423b8f7705a2490c60f44f989fe3b3c84884f90dce0b5c05d86bb054e3f943f78886882f205c0b08cc506ce145c20b82af01f71b9c16b80fa882f29ac41185050a3a1c94733853318360b5c168894722522f421b3c161102e0d9c20b81610a0a240425e86dd1a162b8220bcafd0d4631e21b3c41706cd18ee1b6863a882f1b740b08af886cf0d9c0b08817055e0b741a18b7086cf3e6c0b0836722be4504629883b26461c943938e670d3e14cc20b8ac105a2386a8afcb0114de137c41d436782c2141440b882306cd18ee16b8ac088ef490c16b8c1e86cf29ac23b8afc82fb0d9c31d817c9a17416c0c78d0aa283137c36e8a02920320ec4804c539076280a23bc36f227a461c8b8829f18f211dc6295137831e18f475044f98dce1eec27c51258d7a1db43385113823a3b3a2e8c2e50ba1166e5f28ce685430a842cd50df887e335a817c2891e693176172821f061240bc84a416182c2145c62e8441001d42ee9218a8e9a1718f485d4c01990614cc4824b19827e06147e94ac785aa291a446c7250d4f399c92145f98c1242542eec3431421176e40b841483130d1c84e4187a1be1caa0b0d1130a0a136c40b8161030e062421f918900321c9473385db20b60b5c5fe45db887e136c00c91248313061c26d8c8306d2062466b41878dce0b5c28b80fb81f60b6c33a8ecf222e1aec05d820f054e1f3444341618a0a205c0b0818723121c9473590e1087e136c00c8505102e0b5c6008e71158d061e26d8c8306d2061c0c4c63d22e1061e26d93331631058640b818705ae0b7428291890e561a2421f84db00320b6c0c4883b154a05846854189887e136c00c8c24830f0b6c16b84db102e3e6c76780a7030e20ec7d48aca830f141458c888d17d630dc1b7828124e64b74965851d1e4218c40c28187031203a439385db0bba403476d8c6d06b24a6c14a85f90d4d444e89b9112a27f0b5c51f5137a26e44fc16b84db0a0614743928e670a6628fa89fc2d709b6140c28e86e50e4a399c29982db173544de53c84db0a061474393869f231a44d616d8bdea227205c889512585ae3092889c50509b6335c21f918900321cac344911314860b541688a1f02c228c2889c6e505ae0b6c5cf506fa0b641ba885d05b248628e2870c647210520ee1b7883aa0df490c55e4fa98c6e49ca40bc817022a275a7bbca6f128244a45ea4f1f85aa2a5a40bc115102e0d0c16a8b6c9db3370476c935a9c372ab4326835f03be2bec52ec13f0c42429a349cea70eaa39ac3494901a27a2b8220bca0320de2b4a11fc215052d045608a8f1f14ba386c78f8115047e045c454890101620dcc20b89e69c373c7c08b81151335240626d8e1b1eed045678f87e71f3604541b9823e822b3c7c08b851701ba240408a80b1250104564808f1f022e205c11f811506860b54507411586f21cac34e8513015e0452480cf1f12023ea2831c5050dc9240678f8817022e136c282851f0e4e1cac34f8689120246342dc909b05aa22ca81ec66503660b3679a82cd24d13e0612d8a149e3f08fc2899383102d08fe78f823f12f53c7e11f90e114ba205c11f90e1022e136c283851f0e561a244f2899b05aa16e484d898a9a1b2adc2dd8b1e8823198c6e7432f90ce372a11fd03d08221104197872b0d121a743938edb09b6205c78f8d0d0162464c2dc82990bee0464109858700ba3e0454c823f04f9343640b90e1022e0cbc16a8d0c9e3f205c87081170e561a74197841108822adc8c982d5154134361a18a8c88230cbc87088d4865f34348708f1f08821c947338117102e145c73c9181065e15a43928e6b22aa038c92b81870312141c738872720c6175422086fd1db610445db50fd97c216d45ef4f1f9a1a110487081170a2e037422b8e9f1a99343687087e71e3e1c9473585071ce2205c28b8925065f399c8c086311cf2174c735915501c2495c0c282d5065e091493184570392343278fc7270d3e438408b8f1ea1ef334c8638bd8a07b141481e50e185ae205a86fc6892135425e21f81618b72426a07dc0fb02c214fa831c7251cd639c464150498a0e461a81ec4db0a3940e621f8b0aa0530d7c05b901f8b7210fc38186d5219519de33b801a8e07136c38d870321c11aee88b8f351e0a1aea334c5051d8219a280bc43f08822442808c5b920c50b8e1b682e28f2b112c3ca935aa0173b743264ff1836640327edc7e712762f34533825d84ba1482330c2810cc1205e0818817182e3b3465b4fad8bb23c825facbf520de28f27d4c11711f5105e26d84169f4f02c496d4f9fa0ca26b240bc8171f37145c33a4f8184b62b8a757ceaf07f5222e6b4888b1bad08a63118177045127d64d190c713e93d8e2da85b915713ca60b18177003526367b184ae9203230c8c68900902f205c4c68f289eef259c8c6899a9e5310fc26d885518522c2c351836d053e320c93981850c6240341a08c60931b10fc26d9139227a320a40bc98d102d3c7e45f918d11f53a7e05780b11459209647383431151205e08b84db0a2e040c22b8f291d3e))) (q (q (ReplayFast.packedGroup 6 0x14142ec85b921dd2fee7328bac96bb03ec4d5485d8c8e21746ed441d89f61072573c5491bb52b6e1729131033e45bc3738d0a8a9318dc3a9441d8c424954231841d0a912a7e28189e09507442c53a44179d2a43c406280bb082d29b62258c289413112c53c49f389be2dea4e4d323250a1c924ddd1e91cfd25fe27a924e818f1fcc09e80c684173dbc1054297a21a0a5a404c1230ce91c560038003038119c6338826704b2382a338cdf704c237ba12fc25f04c209ac691425f9c16097c6a042658ce209941338d408ce337dc1358d1c8ba34c7469845ab806a0e82272c059037112e6002915282470b6c091443382623cca18cc3190e2a19c2195c32b064d10b602b81d4882f1f1c85843198a1244da13fc1cf00fe484a0aec36f0c6e202209ec2eb02ba04f2091c12319b508061b28e7d1cf5057e17292eb0b32452c2ba8f1482570dbc4cc412397ba057c09182dd025644b416b87c1136104ae0af82dd025626c400882010206278c73a8db304fe309c11b8b7c84ff0d0c5ae412b82be048c16e8f3505ca13e437382d7107631e413f84fb237a278c09581a9247104ae0638431086604ac7998e8884ff278c1a18e1a8247057c737912d136244c40cf8e8f05ba444c091811f023a073c26484d1218612e42d5916f085a0bac4dd415f97ba09fc2e8815f05ae2b242ec82dd153e272416b8ac906da0a048888a0906be4d7420b8b110d521394536427f85ae17440af82dd04fe44441b78a7706be320419c8b3f06322d7213fd11126ba0b9463c827f1fd6182430f849f1cfe1a7c3a489f3034e4bc453b8f9506560d7c001806f12fe08bc7b849f393e64964536c35f05ca077c09f921303ad27ce5108a830b1618dc32a427f85ca09fc24f835f0d3e463460e8cbd0bb213947be81df030a04fc90981ce9363191c9358dda93470cfc54f45d185ba17424bfcb3f06de143414085d91cf61ba47be876b05c2061436d89a28ba3317c19f8b7c8b572fec19f8e1a84ff16ac70d415f97ba0b5c4d885d115920db44bf815f14120b7413f44179cce1b5c37184170cd509fe8a38aff09f6176454f827f13930ce4573427f85ca200441d86091622053413f415f8ba226c40af8ae706720b7454f49b18ba225fc1a08ada8ba30b5c2e88e9d06de02d44e489b121a225ac1af83198bb20a0428689f31efa1ba43b5831920f109fe32684e504fd174616b8e6f02be1744172849f0d3e29dc3268ccf148b0b7441d45d18a1a0dbc4d882810bb23df433781850ed649a436d92448b57291453682a78bb2162c962415f85ca0b7427f85d11e6a445c76788010b56057c78182a7025204947f2861f0a6a16647b892ab1bc939d62ec8c2697f731545fd914714a539be4f182dd18be0cf45be4e1b967e28848a38b729a971884862420b84164394219412d8102113c096479d828a0002123c28b048e1e720f6c4ff21a607b256ccad9225d342e077807f19ab10240e74c8780fe430a435ce8f226214044354c798cc6321a629c3551cfd10260ad816b003508262c58408840f081c10486e297eb352c4d54b718a1218dc7508ed720d12b861b78042947b183c1ae906093eb142431b91071d4127ae09f906a93b70dbc3d8447988ba11e2112c22500351ec63d8909c8ec742743b191de934b42b431b87690d0a1dc24d1c8270571227e221889e933b1764960499989c220c2075d24301d5262614491ba930f07a40af8dbe8e2f117438b496f9efe176489244bb816216e425d86d092bf0d6c87440b593c619cc05a48ab820635b244fd087097712ec83e40eba4ae45548c0812f01d618e400044098be2102475441b38aea420a0c1c3f10aee0fa205ac67513ce02d40c189db133216dc0d988a7238625942798ef7102a46ec4bc809b245e26a416a8989067e0ce44db8f35138106ce4ed85b706c206cc4b28ef7102a029c4bc850d0da20b5c4d441b393b60b5c4d48f3d05ba26220c1c0b50b9e279c0c189a313ea16ec2e4875512da39ac73388151302495c85690a1230206144f789cb0c62497480689eb0c52414a0c1c9e709ce02d42e785b50366060c77b8815014e496c455895f113e41f44c948ab9336431c3ae86890b6a22ac44d844321360b544b748aba18e1d7436987551cce0d8405385b523020b547c882991a2619441328e6f1139060e2da8182836716d40d98ef7102a029c16b88ab12bf0d84863875d0da6432c4d548ab8b6a139c4b889930a1a39ec961876706ba39b44ca865920ca18344ce41b392ce17244cd418381ba354c0c180b1015e257a0c1c899016e227a05ac9d713ca279c2da84e705b60b4405a81831dee2054053889b20fa25ca0c1c9e705b602d416888ab0bb206cc7cc818312ba038439b41b39132226c1b191c526924b0c3aa85091cce251c4f981b3114922ae4508f9912c102d616889e70b6a139c16d80b51dee029c455844320fa26943ae868921360b644c349a58b6a139c9478659134a18347cf48ab8a1a16d427388a1258639ec1ae8767114639b483286590c1a22aa3d3c5d9135502d605a8961245e226205acf990a1a16d41b191c523f24b0c3aa875f016a1e9c73586b124ae45547688e9682af04bc0ab4901830a4972443c17d097a4cca23bccd51211105e3188e7486cf14141b4863d1a1612f48b840fb902e058407d90e1196503ee20b83671f36) (ReplayFast.packedGroup 6 0x177426f93330a3a228c8058bfe8bbb1a8c51c42a19b821c9c26e93330f820b948478a471db228920c4c18901f6176c4b988a10dde3bca0c4c85f0542062474085030bf2177445089b312c226d4225872f228a1c9439386091cd61a7c7bf8e97134e04fc85345dd8bf20a8442f8189022e3a043d482e505b217746e08665122517763938995211e17723d4c86b17f917e6150885f0312045c4b985f9119506263d48507110e23c426e8dc126661c9c3e082e5211e062445b48f1936e244a42fc2a111e23a0467c91c10a06217c09f851d0e4a1c9c7338707215a2b3423c8ac491e31ea428388870d461f041728e7f0e4a37042908913089630f2443c8a11366264c84f89b490d70634443485f89ba136461947c1980e2e5476c8c048f532b344658acb0f2a2a92150cac30f521f0408b923510ba0b9479a82d9054249ec7ac92388f83141c42f87c10a42147426f93250896291a3e0c36f0a0e1c943938e6b1cce1a7c6e8866d24ae18c40c2900d14722e5489989048f53419456185070f5226b43fd87251cce3d9c31c837f134d1ea656185070f521fec290890d089630c23d4cac30e4a39ac6e887a909b20dfc5ff47a98e4a2b0c1bf8fb88627136c4e4422189b2308a029c31300a608845fb8adb0d5b0b74334cbfd06722cea110c31300a62fdc89682210f822172110d12d10ba0b9479a91311c16088494e87a880a70c4c0298bf716ba3e6c4d590d105ba0b6c51f86ad0cd20d0c5a046698cd22e6a356c2dd24aa350442e82e518f119a608182dd0cd22174172815f18f24902334c4df2272141428e87270d3e193489e8bfe80a70c4c5fb831300a506264df8a4880a7014c40b80fb135226bc4d984db202e18dc3d3866880a726ac02981891cca3a042fc88b7264a1cbc43589c90e4e0b941a3869f211e3c744899235121917e633287271d021ab491a82d90bf223c4172908f132b0d0c5a148f186ce0d0c59a45f99d0217e452446ad8e4e1c1c34f87251cce1ab484e83471e3a308a356ca4106ce136451c834318ba28420c4c90b00a6265433287250e4e399c34f8edb03121ab426f913311462e7c172909d211e0d1c5d28a5d03bd1ab651289bf148642d4524909d147249541a7834705ca4842332c5210896291c3978c3683131c943938e670d3e28fc8998b9d173e062478e405384f2045c289805311e222dc992850506be21ac28e82e50e4e1ab434f8f0f1e3a2432029c51300a647447874053822e014c28284df225214745d188a3173a1c942258ff11986399c318927880a709e452084d9227a28e479a8665013e014c07f49bf948e1e5451249b7987a2e9468e8a488f13382c1c645f986ce18dc51c878905ca17e24cac38d1c162172451d13d172921ae89e890490bf22844b091291325181629b8f508627181416d83130c0a217c6308bab0bb214cc140876b10d61b6c61f836505ba2d2242fc3130c0a0b6c45190d11c3603ec4db8855153e26fc42f899491470db46308a4f0bb2137c79048618bb20dc2302c31312360c4c3028e811146045c16c85170a0a4384747819f226245bc2648b0f18c2410c33a8355210e16c4333900f0562214e43081d4903f20fc21087d78f8e07e2302c3130c0a246a2f3c4df0bcd18164518313225a1f5c20a8503103e140c59642f18c0a0bc240fc44b15151f5e18988a30a2e19d488b84ff03623b3c16f881f10a61f5a40fc8a3103e030406887c721312cb61898a4f224e2eaa559c36d0085282605780ad1751228e1898a0911463a0455993251f512ace4518e8106da0c1c44c8a549147045c15788a3156626fc7328637089617644db84db0cd1228e4518ab39cca03ea504c31314120db455993251f5a247a559c505060e2a2e5d9912914a92826189891b0626386c1578b0f264e490a432d043268d218692981f88fa714bc10745e78896179a3d4c09f00351d4e53f84791515124e43a91291411105e6688be919bd0c6e539912917b10c668018d0686270c643e98b7b030a2b6c16e87b905b644b420b85170a0a0db433a83130c6e19b43b48713231e0c6c63e836d0cda1dac36d8ab2863705bc3109255061e124c87643138c8e0db428281030e4619bc3b586db10c20c6c7098c7f062608dc59687a917190c6e1b685050cde1dac36d88650ea60d7c14086e905720c6c63f4b7b83f203bc079811f19a92ace6688b7906ca2f62430c86114611f4e18c87d3225a105426f8fa89133137c4e447d38fa644b420a8f9b1132188492a9215084e3a4244cd2430eda1c6c45f850314122dec28c47d39d2a13248ee43199bca0c643e989670fa60b741a18a1a90c3218486d47d3a1a203ec6f743eb9d82109218ccde506323e6c3e988990a0a25b41f58533089616c43b692550e36435c4b447d38a2e0dcc157885b02062acc22b8e410fa6393426d8e4a956741941c68e0b1386277c26c825a86330c6445f8a09156629e218ccf9b01f641941b9838d082a382c7378e4d124a0c644a24e6f86ce31f464184d90419392e28292430eda1c6c37785189c3709e440b4e0b80a644aa6fbc53314f109e627e81e904f207aa6f7c9e505ba040c2ec898b0b160ce44e1815f1c95379626f8fa906da3c8489e85d90e4644e46414db386da3eb45ef4d418a261074812817702c61e8a691d13d176d347622593692265342e2239126997b)) (q (ReplayFast.packedGroup 6 0x22a202ac307010617e402984990c8e06ec28b816102e6365c6ed849b1b863b9c33a84ff130e0154081888a82e70d9c0b984df06d6140c28e829f0e4a064c733922713950d9e4c0879d12b905863ca83671cd61c9441081610e5e41940b947959302226c2259327244d1d66392885b0a410d9e7bf91b511490c1e04185f900a61b7418380fb0a2e0d9c91a867486cf0d9c18380fb0932145c2f986748d1b14d47cb45f385ca13d492a8621100216f4853830b04da49a47ac800b041e3cd21b3c367060e41942f9436786ce2ba22f9c36718ea137c4ff4307860e25847d4430781f6434418e83068a7f1c94733906e886b13644e4431d89b23ea20b9c96d12de258a0b0d24d1389020e04182db1d01020e2fc8053018a2c1c1b5808302c20c7463d8beb19d60a042e48a8502ce43c40538172863b444463d8beb150a0a041af918d0d521a7c18e849f191505861fe816118f627ba041c0530bf2031458385f3086a33145e88083198e137443d868d014e43c4535408397a244445358823010510d65ed86e306d6141c29f8a8509be105421a851c8a7f14fc26f80839c56251c1af84df0a0e176429986e91efa1d9c17081850d3e020c13f45f38bf203142f946e3a1a20aba2f9c5f3135d1a361af828106d63a6c3aa875d0ebe1b8c36986b105c2204474381de8be714fc3ce8cd68a7f10548688a74865f435c5898ea915350a7689e8a5882e7431c1b085bb053903162fc80c502e6136c63d836b053e49cc89e81850c6240346414115822a0cbc29f85c917760ce4598453f991e0ce45c9432f94460ad619c8c82822b0dac28384db087e462435a87270e561a7c7368689022a46348e28bbd06722cca08ac3fd0b9e045451b8a0f0b6a426a08ad0110be60ad46d840c582e617e402980c5065e045416d853f18f62c7c2e48ab6822b0ff408a832f11060b6c26d853f0d1a32ec55b468da31a451c34f8b130bbb1c9c8bb432f822e0cbc29fc9f914160db465e432f865e23248a388d8865f136c197820d156d0cbe8a38b0a818b05cc1fe811500a644444d690f1018a3d241fe85cf0a2e40e422b8dcb1ace3d8c8cc886682e71e540b985f9065e3e6c06288830a7e4b9463a8cb68a7f0b6c44180c513e614fc53c836b0a0e147421a8bde8a7f220c06289f318e910d6393869f0e4a39ac1af8fd703be029c2ee40c5a00a059c87880bb018a14fc305806f039d0cbe28b867502e61e542fc832f110627cc3ac432f822e3a5421a911109ae173c28b87e708ae1a34197479582e61e543e085f8907b0dac28381f7223a1af426f84d90eda39ec53f47c1902e4344083883d09ba141c28e87251cce0dfc3e09333084920f640b90d105b620f466f879d14f520f640b8507107a352c92a85b110a2137c5308a79088a421a428c5070a3a1c94733885106224ccc34048518a0e1474392836b18ea29e45ef8c8305020d7c4dd483d8a0e27cc28e87250e4e399c34f842513e637dc73d8db30c9a33423e0cc83107a1f0452c4417882e29e23cac5f900a63e6c40b85170202040c3ca8d4b10fa11646e68d6701ce39323cac75909b2334491789448eb34c54726938082e717e402981730f2a1d642828517160214cc3b6871b0ff62bec44186748eb3145c3cb8b0d05b610d444189610a0a147439287271cce1a7c6fb89bf06be077c09f875905ba2b8c19c8a988f2b045c42888d3155a2c04106879509be280a428c505022e10d4522888318d625f44288a40948b25845224795a2221e545814851955e214443e934b11b129162828c7511b22adc8948a0a94832c7c10688da82e717e40298173102e4344585879d140905ce0b9811714822adc4fc88c909be0832520ca4111b24e145054a4190a24c9463a48518a0a21448938a0490f70a0443d935a82e705cc7cd49b78bb22c2a0b9c173060e13644db49bf98ea2ada183cb13060e235a4dbcc7516150a763aa875d0dc61b4c17091e3053926be07d89d882af0d8c283911d053e147476e8156935b45d474049a788821a324cec4470d192656073894c9327137426f8a7a92fb137426f8a0c92c3137c26c8a0691e303ec4f748a381f625f2443c077003521ae8cc894a90bf137426c8b14903717646f547d58b6e0d844ce47c189be0dac283829f223a147401f80e90e4e39b474d80b88f53137c26c8a7e8f3b137c63a466590a223520c4c69f031117e60a08bf68bbb04fc3774477a02e11da0a0c1410543195c7cd4157807e055c0ef41418282014c5618c2b05424444283885d05ca4d7433242a1a222220c15081c30bf228fc16d85070a3a1c9c34f87251cd612640e1836f227a45c48aa92570c6200fc0c2900d0bb91d6617281a704fd1bbe0fa81f7030a03840e7827f00de01dc1aa87590fa917e615085070a3a1c9c34f87251cd6126408b836f227a45c48aa92570c6200fc0c2900d147217765ff881b03122e52150c4df09b229020c4c35f1fae02a40ef801f0f3905f60c9817c8293069c320832d0b0612d20a0cbf700a626ac0c480fb21a22b0c283814902820b9416d82a10dde29220a0d0d1020e0b6c0a0414981f60b6c86881070bf205041728a448283141c2ee84df26661474451881b0e4e0d7c1b7869f03be078414f911d0282052404a45f98a0e17e417286658cca1bbe26f838987121472332c50714820e243fd45f98a0e) (ReplayFast.packedGroup 6 0xc74003814106d60dfc04185030a3a0a7c39381850e0e39b40e9813f02ce11e4179808303a6059c09f831d0ea64d6c53d4479946e11e4517431da3ee2a020bec2f3000e020c029817d06fe050407a9111063a281a1c4c0e724dd05f6179800702820dac1bf808301ea444425e817d05ca0b741c484d709b21ea44008a1d0c1218dc73f858b0e9219521c4c2f3010605041b5817d05ca140c1c4417d82fa272225ec2f3000e03d48888141097a4c94073883c897b0bcc003814106fe03d48889315117d05f625e84d902fa296a2b8c36b053e4c540c988ba8ab71c94733924302810dfe26f82c985e6001c0418fa902810b1626f824786d62722003c2d705aa001a0a2c5070a3a1c9c1b187830816055a003c0f5000e3e6c16481451106091a0a2c0f51f3644441bf80f5000e0b241629325119e03d499282c925c203d416485070a3a156c393869f0e4a39ac1cc8fd7016644f415989270f02051404ad257012a45522add13d11e914562258cd086ff03d47cd911106fe141c2ad80f50a2a1c947338007059242d4283912914b1156e51680f5000e0b2426f8d2286ff03d400382c9058a25841bf8505225227dc19c89fe86ff0b141bf45158a42147422587a885930b94164437fa27a2aa2164c3192425056e7d38ded1559001e16280f503aa075c0ad816b05920c6400381a50ba6094c296857923923dc2164c0f503ae3a4418c80f502ce0b22145cedf0516094a18cc2e51cd240bc20443079dc6472a003c1c1000e015c18c42c98a0a0b2426c87fb06a21c9473382c7060e112c893837e89f7220c0b792550c42073c187871521d90dfe85a8a14860f42d459142c991d228748948b2a800f3dc492380570382094c0039008858f42d447042c581ea1f2c07a82d7225a091a07ac0f505e60b4402a41718896111449c40f582e20b1407d89dd01ea0b1c99187271cda1c9473582c91efe0dfc4e08997218e2732164c9791306431c4b842c781f6205c45189d911e2267c4f885071ae10b160b8881701ea0bcc02a82d705aa0b14172883b1e6a0df4144853d24ea036c76742c585e6015416b841d0bb50aae20e86472116271a14ec467186903c60c183f10b3215442a7919c817b0a2407883f7017a0292145c581096905c60b882f305ae0152124cf31257105c628b867502e20bcc02a82d510760b9412385170cea1884179805505aa352c22c887d0b3e390a0b8c24905ca03d40b885170a2a0bcc02a867505aa057c63c837d1e024b4429e9275058a10bc76a841b1b8d09260b88247883a1052117c2c7048a1eda0b8c2f300aa0b5407a85170cea13ec0b880e1058e0b2c95b828b085608bc6838505085e091c29087250e4e39ac34f85e7055620a489041718a2e19d427d82f300aa0b5407a82b3053a05c48df8ed50fde029c1248247060d092616482c104921732183c30700ba4944047804f077617cc42d842f0ab6364c6ca83370ae117ce29087310e4a14147358e670bce0d0c34045e7913a238473888c6860f0c1c21785d38632491a183c5211cee1c947358a9916ae37444c5429d8a2e19d41798055048e0a72117d15d045e14b43ec424789f60b5417288010c3e186418382c9048d0c1e1728f150c821ef214ec29d060d17368db828b0bcd156e332818b1906112c492451389be136c4b244959a921c9a249c3c51c5d0126024921e885f1d5c74c88ec883b1264870426f84de0c2a043c04d010d0e661af84df03bd0df61728f0124d10b362c985950a8508a68ac82290c350b1627f872d260503d607a82f300aa145c16b86ba81eb145c1798055058a0df407a80f701f20b3416182d105aa1f440fe838d099e132433a841d02ee0e6424a441d81c20bcc02a829d1b8e14842ad87270d3e0aaa1bec1f9058b107424c82f300aa0b5c16280f701f20b0c3e88f351eb50b16179805505aa07e4179805505a20b1428b837d05ca20ec33a437d85e6015416882c525fe419420e8499037a4c341be81ff09a23cac43e8dc686fb107424c82f300aa0b4416292ff037a015c832930d1eb61d1428b843703fe134433a8647002a20ec6ed85b121da0d5468382cf0ba64cb431c8b5e858b07e4179805505a20b141be82e50f1206a493a927d22b23e0c2178f331ff23fba1bec2c5083a126495a8dc71ad2343c0868824858b07e420e84990a2e0bcc02a845905a20eec24982e502be3cd478092d1058a0afc1dc837c89270eec6b492b509260e3476a805700b2108c57283ed1fc60df2249d2b51a1e46bc7ad80d724ea037c6a78775037e0424572889c883b0bcc02a82d70bb6105428b86750a260bcc02a8e810b9a409407b80f9083a40f470d829d1b8d1076794841c853b14142499325053a14722f3cb5b0b86150a2e6d0250a2e11646a58e81086e386c17980550a421c9c34f80e1207a0b54155855b858e2b921b3c71d09610c1e290829d8e4e1a7c3928e670d022ee426c829d0c9a348a155d2e31f020aac4c8889d0bce2612155c307029a0aaa183cf8103be0d7c89e8b2282e7118c7774055860e020c2fc805300aa145c33a817305ca12641b3862124aa429c185855b0f5e0b6c2f985cd26be3eca1b3c49902e61a341b3837f0e4a208439789688d1b0b9416d82dd09fe3cd4767911710023f9434687ae86cf26041b38c7b21a225e20b9c2e50f2a39fc3ac416197ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9473390ad025e31b2164c0e301ca00020a3c61308c2051c8c84297800e2eb41058ba6846f445c76781b1017605642b7420b89b610e41c0820b0e4e146426184c106f5082e37e8707108106864108cb0833b11bc36c419789b6269a0c3cadd0a6617e209ec7330d4904be28384df0a3a31d407cc7251cd6495c393869f09be0d7c1cc8fd7016604bc04ace6b06de081c04a40f3992a172465740ef80222aba063c007175502f67b08180807313d426a83f712fd004601c8011225a105201cc1871cbe00e400880dd0a06145c22b87e7017a031c8938d4d015e2f32063c0bd007200443f3851708ae037453c8a2d000e299c2dc80b1113e355c2e786631ab6293c51f82fd05f60b5425e8d44817b00e400880dd264a22fc4a5801111f6004401c87e71276145c22b8503016e16e46ab935f0b4a3564726811505aa239a01cc1871cbe00440c380070a2e10740cf8e8f2262134401c82df00a6410c7af8015256219d415285c30b7a0d5c78c85430cc6090c196821104fa021422c887d250500e6747819f027a44c43c880f9000a133c4bf4011802200e40c380c705ae02f463b8bfd176e40a464140c7802200e40c38e5f05ae02f451c8a2714ae0db465e8c82817b44c4373819f01de04f444390c2802300e40c380771cbe1fac282801105ae014c4af8bdb05023092008c369000e00445188a6b148632f45424077a25e03cc07787ad00ed0046008833514a101de0d091d7032d00e60c38007017a13d474791310dce067c64384d101de031c09e820b00361eb403b8038817b06740c380bd00a608dc1b6912d0e4636d41bf8766846f061c05e810300a6126432382dd0f7208dc64185d90c6e395211bd05b0ece0b8c11b8331166108de82d876705c618f42ec8e13046e2ca20cec2dd030e02f4334419788c62b6205ed383106e02f4267819d032e25fa0c3c2c9052e061c18d8053068e10042ed850523b211e43d08cd28bb7014c47e893d121a254c1b6906d0f62249c89c82ae88030d1c14b82c9000e445c0d88ecf25de036c8988792868f0c6c0298187052e0b241a38c2319a60db483690ff18fa1d5489c8e67213a0aba1a3c2c925520c6c0c38ecf01821f1c2828bd918460a040fc8cd101c2177a18dc187052e0b2400388690a0a0c6c8ec8c5b068e10043d08479888232c2200c297030e0b24003831b19a50d1e14b818712890c6e43485da830f0a5c16485e7068e061c30d80530636100422085f3182d100628284d90a323bac39286a718550c6e22e8053129a0d745b88b190ef9061e0c382c9052e179c977912f055e44c488b813f068e014c2b88441066a31da0c3c2c9052e179c977912f055e44c488b813f068e014c26c831b030d0d1e2f38297059244b4157861f08020d1c23c844105aa196e19f8b6c88f3141477582d5067e2e021a3c50509b2001c7a585190e4a1c9c7338e6d213a0d1c8348c62880311e43f384008c3f0b2414b85e7000e176a2f3d12d0bce0b24434805309fa136414b82af08ba07a409f877d09f630aa200c5050801179e16482970bce186e89682ae8bcf445c09f886900a613642f3857109f629b22f3d117027e21a402984d909f6242a18dc31b0ecd15c628284d90ae214622edd11709fe1f0c8dd82890cb50c6e3839374852f0b2489690d10636014c14b82dd1846176c66685dd24861d9c73690f68bbb0cfc5b7429785920c6c029912d21a2001c2ee85e70c3632cc3098bdb19b20d6414082dd0b761f7c14b461b859217742f3831b00a6490c3b3833f1cda420416e8b808be70db465c919f2101179e18d805305ba0cfc59d45dd8592176e88b81b11d9e056405d87a30fad15c67e3937486374e0c41b84c9033a065c6df42c98ae20b24282831a859315c416489448b9b43844a34571859215c42828b17000e246c282800722522eaa2b8c5710592001c89685cd0ba7067c1ff91308b9b15c428284d90a3a1c947338a828ae3001c527855b85aa0c7619f8a1a85930b248968ccd0ab6137c7d4831c8ab729cc164c2d700a60b2429fcffd0d3e177227dc36d106112f68228da288f3001c48d44019dd625321ffd043253a06040e94389a1521dac36d82bd17b10dfe5ed82e318fd0c7616b831d0d590b2616b82dd05920c76898819f023e0752164c05314b20cc450d427f82de4daa0c9c16b00f6075a0c3d05b124905f622588fa82cf064c86b415786de1c5c85687630eda0ffc2008702822b16e421f81870a31001e0b3815705e6001c029817d022a25f4164417d81ea059c72f817d09b6137c0b392550b620454179800700a603d450191431402282c22285890a42064e99585f682fb0bcc0038053022a03d40b3935d0106140c29f851c82af397c07a411581ea059c72f817d13260bcc07a81671cbe05f4003814106d605bc04185030a3a0a7c3928185032639ac0ab81d704fe01fc17291ad024a04543778c7682af0bcc00380830a0614743938e6d02820dac98a80f502ce397c0be847103860c74844860902ae4c644a64157920622d43bc8156863b0dac14f8193262a24b42b8878102ad05f617980f502ce4d7492a8621000e014c90a817d05ba109c27d417d85e603d40b38e5f26ba001c0a0808302fa0e24992417d86d6126498a829f18ea1a5a0b3c2f3000e014c041850302fa059c42f855b0a39059e17980f502fa) (ReplayFast.packedGroup 6 0x21fa0b3c06700221364225825d140904f609e8a550b3a2b7209ec44b027a141c85b8a4e827b136412e89fc80cf008c26c80010022001c1719117027e235448d80670c2604f404282d512220dac19a90b312563e8c4a3413d92360cfc4764067800e000401182e30022445c09f8ecf014e235448d835902b206c426c8067027a0214309836f066a42cc4a3856f03aa03040d38923203e241209ec06700020b7a033c0070002246c16a8061867e239a01ec0d1081e08bc95f847304d1008e7cd801100ce01840118001000e07b47679117027e13640b38507262a1fec39287271db61c1c0c493751032051c19f845f007a112c7a682d5182500f67359315014e070c01e82d51826207412d9381267e455492b887f0ad21754072813d032900f67338e6b014e070c28b8b3716a645543ed873101c6116c01e4189989617e416a859f168a162c6e9416789b22b440f0833f219d019e7cd80610046001c0b3844709b2141c28c872b0d3a1c9c38387251cd6267488b813f1d9e029c0e1806706b2184c751814708f60e0c1b7825b22aa495c10382c880cf111c03385f905aa2d220b3c023222e04fc00381ed00c2111c26c80010022059c28285190e4e06243839375055d062626c9117027e3b3c053820b067e068c30987290d0a06220d1cb01152e31d416a8ac08313445c0ac8ecf088e0344206825b03120b5403881a31906090413e832d0aea0dda0d1cc750ee22af43189118831332ac5508a930caa31d431892bf151d059e88b813f1d9e029c1058159088e136456e8ad30b12141463a825b01a2059c28c85f9159e16c4394824503464c0c342832d0c1218c43b8406189b200040038061122e0cfc47182d5126e31d448340619f36008c0008011000e445c09f8ecf014e082c26c8061031221f42839117027e3b3c053820b02b2136428c87250e4e1ca473387070d0a0cfc9ba8947042e250447680d1081a460412d86312232320a10bc613222e04fc76780a7041613642c48655066a18c410b88e518ea0b544844217a22e056476780d1081a085c63a8c012232237a10bc2d5257e0b1a0c4c91f1232111428385190e4a399c88b81591d9e03448568c752302096c4a385f90c62245420692bc80c3136446688d9067e231c16a8c751195008e0008023000e00440ef853f000e00440ef806109b22804532829f05aa055619f8a1680c3136445e88d1122e0d7c0a9806e80470b8c26c844704ba000400881c3000e0624283899d0a321c94393872b1cd61c1c17e835906f612641b7915524ae102c07180e506fe291c0a3825b032a1a9416a86791446085c0aa8061070602ac011437f888e136428385190e4a399c73c91810ad239ac8aa80e506b21c9c1b7840b24ae12640e185d509b214643938707028e096c3198589032a059c35285b30e650dee22384d90a0e14643928e67215a105217ec44704ba293a0c4c4d9088e09740c484d9141631d44fd82d505f906260c489fc85c70004008800709b21414171851d0e4e1a7c18d8ffd118631d445b82d5067e22ca18dc91f025e22e2171c8cd0a7e22c214fc5071c5642dc51d41e1957e083457a41df9496312c48b8ad10a0e42da0c4d3851199055e28381d703aa04fc0c2932f0731045656e8a91212e2b4a037c507092a147200bc36f028900067cd82e302ae001c00081ed222e3b3c09f9101014e01bc11b801705ba167c0c4811503be0cfc5c341df84163dc45b4411589b6141c2dc843f022a146439386fd0e0e104c262881916f106268688189067e2dd20c4d0d1067e4c2463a90d105ae2ce200bd0d10a0e0dbc00b8c6918ae082c6254017802e32f40594017a1a2314462184d9002e02ce16b85f880030b8c28381570932070c0c48359053e1ea41c0851d0a7e1c9439388851cd61a7c89e925722aa07840ef803f015202cc0a18000853f0b8c0c48107025e0a7c16e837a853f041c09784d905ba0b5c63a833f1421062617181570932070c003831b0a0e1ea452a883918d20dbc28e913d223a0a7c393803f03110c6e083812f149d0b8e0ab8011000e0b8c86891171d9e2b5409f80a7046e0c6c200820b06fe2bd2200cb1306ff141420e431b8c2e2c0463a833f1e3e2b02171c011000e2b544b082dd05ae0b8c63a843885c70cfc54741578a2e19d418d8011000e0b8c0f691171d9e141409f80a70802055c230837f05ba2e34094821521be368a1bfd117027e136c1bf8cd088c30d6426d85b9087e045480f85190e061c9c3b686fd0e0e104c26290ad10322e0c16a8c2c82af136c2308c6d02ae31a2230c4db0b7210fc08a87030eda42b416e8b4c88033b3c0539117027e1414200841d05ba10e619f8aa0883b0d6426d85b9087e045480f85190e4e1bf43838413098a2064198440189b62b7408a82dd15210e0616e833f14450cc656282d515350c6e7cd82e3222e04fc868801106360cc465990d107020b742ee438189b20dfe9ba90af0e090cc6868861715f62bf4309863b21650c6e00390d1189d0b8e08382e30636141c19884df0a3a14fc3928e67215a04bc670433186360b8c16e833106f70cfc50e433186620cfc50f433186de10d218dc2e300220c6c16e82d706620d1e19f8a9a86630cc419f8a9c86633c443828e67067e42ea18dc2dd05fb0cfc4fb42e38022001c56a8a4f020e001c26f85070a3a)) (q (ReplayFast.packedGroup 6 0x5c003809517562abc28384df11f621d45e0851f0e4e1a7c5ed80d1967a4c8204ac017002200fc26f93230e4a399c8568aae80c3005c5ef803f000e005c26f8061175602ac43c85070a3e1c9c34f9321028605443f4872b0d121be43928e6b06b616241b7933f2702455404a82070ad218cc2ea8109090a0f442a387188167355434940ab8156005c5ef40ab800201bc00b8bc1007e137c0308507088a147c393869f0e4a041c00b800717560d6c99087e902a2050c04ac0190129018600b80ee807f005c0008e5f1459005e05980ab007e141c0038017129644cc8938c610d5239ac8da833f18520b542174017807e02ac28390b70166005c003836f12360344042806081a300fc0ab80aa8167005c04080ab007e0dbc0ab406f81020b7403740a98a0e427a01fc2a1007d01be227838f01e100fe0008e5f14f6000472f8a79007e00040558e5f000e22fc9178a4f0ab628fa01fc001002e00fc0008e5f14f202ac1b780011cbe299c65e913e807f0b7401f401781a2005c05980ab0a0e24c485b8c9c802f02ac059806f0a0e137c0e180a909be005a054c6831d4d01be05585070166342c0728007000202ac06880b301c603e42838d0b06be137c0e1806f0a3a054439287271cd6399c34f8fd7015204543cc80eb05aa244208ac0b30156141c685812e81f3141c6858e5f0635038e00084f70156141c0598d0b01a2397c00390d50636167c05580b306be038c08a40e5815602cc26f850701a2256c0b8851f0e4a399c00887dd01f102ce05980d10156000472f80e514ca22f491782d51475039605980d10156000472f80e51186111c29087251cd646d456340e5888a14843928e670a0e397c85482d5147d02ce06880011cbe004400380b302aa077a059c0d10002397c0038517045603942cf80e31166288c2258589016503960008e5f000e145c52a8a13088a16342cf80b281c7085407140d185ba3e6c0558001000e13dc2cf90d501a20d7c072833f16ca045626f806f027e04542c4835106de27248b28b8c822b0be46d340e581a2167c0838c4501ca04bc5a740e58b1e374a068ce5f01a2293a071c58f1be9034672f831c8157004458580d10156004428290b711a9034600880011cbe2812059c4591b9102ae16e80ab0022001c21c8adc81570b7428b86750156000472f8011000e00fc059833f13ee14143728a96816727f48318ad28157001c00880011cbe02ac16b833f13ee2a5454784df10c502ae4fe8ad109be111400c80b28127200c741801a80e321c46f4403f8102169c1c7844f030616641f84001800200fc5ec40679c0a2f3201fc03f0a0e0004003806700e22fc45d9835d0f0501c60338071007e141c00080ab0126141c26c844b1c563bac5d282d5067e2cca049c90302fa3baa033c00117be02ac0338ecf014e445c09f84ff00e200fc28384d90002184c1b790b3066a0abc06891bb0126038c3fd9381223a45c439385d70baa03943198707028e11f45e6880d0709038e47a8387034e082c47b81d5067e021446e40d189b2184c1b79117027e42cc15781591d9e001c0f685070a2e034401d88fb08961fec9c0911d22e21c9c2eb85d501c618c431987072406051c23e851b204d01c67cd807100ce434401f84d90002445c767813f014e04545ea836f0c26082c8598bc9046e2faa08ac00109b231d4063c2d7173501c603390d1007e141c000800717662ea421f85ff21ae2ed439291171d9e399c09f80a7052e42b411b8bae80cf00fc28384d90002019c05580710a3a1c9c34f8ffd067e22d45078e2b05aa2892055c001018d019e00080670a7e000416e833f141d01c629f8a3480cf13640038bb318ea02ca01fc0ef0003145c0008674801f0cfc5c440018002003c28a800f007e00047678067014e1aac03882d5184501c60078071067e2de2038c00f000e316a033c03f222e0564767800703da0004007801115ae0d640338ac505022c4c225850506da42a42ec84bb0ed61db457d86db0d121c6c06882b90bea0cbc038823523e9019e56b82b3067e0cc201fc011001e2c140008cd10a0e42dc539400180022514007c00f1f3500f619f8aa2804726dc561400f804613640008011000e019c05581ed222e06c4767813f02b2029c0078359007a00fc28386130ff61c9c38d8edb0e0e4dd41578da51bb23e0c6ea82930ade0cd417a809919060d4c6b481a703e2365a01fc359014e13643098505066a320c01f844116020344060803b0ade0abc22e93750c6e42cc382870b0e0e0d3c733870f0da61d2c14a84bf093a0cfc32a8219075100fe2b882af034e075419f8085154100f600380110002008c03380ab03da003c26c81c3089600fc033844b000e00440008023015607b40078ecf014e445c09f84d90ae20cfc157850504b6435c20e87251cce42a401e808505aa07540d38abc807b445c0ac8a93152e069c20781d4801f318428b8ecf222e056426c844b007a43cc3928e67267e42b431882af24060344007403da22e056476781b109b2141412d90d7159e1c943958e670d12061c16a8a91007a0452055c0670022001c09e80ab0a7e29e2055c0070022019c09e84d90386112c0b3803f8a0e147c39287271db61c1c0a38e671cd6112c1ac836f267e4e0412d925722aa42b410386330c6a175401f80e3032a1a9433c87330156) (ReplayFast.packedGroup 6 0x3b54060801b1cca397c17981ed015630e45648c2f0c6e184c19a90ad134a0cfc601876918222cfc342840f048247d432a40ab80023b540538e650a1202ac58d80a9156902ae055800101ce0db4856876b0db64a2c7b28bdc81570004284895711fe02a6854808386b21d9c44786e88033397c00c905d027e19cc0418c33159a04ac6104083803219cc82e813f1cbe0db40418b0313322c5204ac5d919bd020e04180e7003219cc77b80a709e6397c04a91b90152339c5f38cc10b72227a054c2f30c52184c6be4095a0ba04fc72f8cd306da184c85984e1067e0b645bb4083803219cc82e813f1cbe254c46d812b128500660008e5f0a120064665895919da2c7461d8ce509c21764221836f01ce117473c88811d921d9c3b591d30d0e1a7436d82d90806044c15d8263172100660008e5f222e04fc0418019183a2b240958c2e8033000488b813f06da006457f89991621006688b813f01ce0254000850901520064664886117a502a60008ce310c22f8a04ac001012a48bc664409586da445c09f89990002338c22188810b160b645c240838002253c487893f0033138427d400785ca36847f740018002020c00c800705aa0d0c5a44055952a018c097405386862dfa00cc3410003000407a89b9000203bc16a8006802f0c8c8414001800e0b4400040078032005c00389ab000203ac7404007802e26ac054800701e201547cd800700020b640818499002e014c179851710ba3a3c0cf913122de1344821835505da16bc2968231121629b404a85c710a6005204ac4571e7e368c15882fb082101560548055012902a600380f10a06005c4d58007002e145c0008e5f02a2207c3f392f501c2147c395869d121619d42f28ece812b005c003805301e222dc07c890c802f005c00cc0070682014a00bc017003202544b384df041a279204ac0070032041c0008e8105b2005c1b6805311320c7202ac001020e3a04003912d00a60bcc2e990e08033005c00c88a90a0a10943b6871b0a3a137c063401981d60db400b93250151005e00b810700aa054400c842480ab005c083800700aa0abc1b680950626275a04ac107000e01541578e5f111a0de40d04055a25a386a00bc143002e0544454401990b64c9a00bc1430a2e040c22b87e71c9a3732003c00701d6006400b80ab0032001c0758055012a27f426f8c7515b90256055809506da00640118db50ece11b45024095800e0064075897a803300642fc8507012a461c0038019028628fa04ac019000e03ac4d54019800e02e40758055018a006426f80e880330b1426f80eb00aa02544f089e5084a26e400c84450ece273c34f80d0818b03ac02a84df018a03a68248c7518c1031621289b913be19ec7fe40b98156040c7668a788157050c00340a9800227247404007800e019e081803f8046375a00bc5f9068225ca003c017007e019c1b58007236a1af43b6909c800f02a400b803f06d6019c041800705e602ac05c8951246a33e40a240b986d610d2055c067007e0dac18989408153005c01f8067028e00fc1b58067000e141c054924d18f642a43b6871b015633e499289c88157001c07a80ab25b24c8a055d35d246a248a054c00705220bcc0558067007e03d4283924d18f642a42ec87670eda3df435e871b030a06448aa882101d224f43c789270152254c05c884b118102a60038eab0c3249a47e0900c802f045c614836f022e03140ab8e81002e02a426e8c2a8153112c35a811501522e6a00bc16702e2055c7408001018a112c08b80170b4e040c4d586a30a422ff4392834305de39fc629904f05da40541ba4167818a112c1b786b5022e17e40ab8e810002059a0b8c157018a045c110844b06de1ad474080010bf2059e1a0816082af3bfc0624117818a039c0808d68818b242c48d80c512963a04000836b0a0e42a42ec87670ed61db47be86db0d7a06140fb816111f64894140929b124a0ae41708826818b005c4a58507215217643b68f7d0e3606344108247264a22a40008ef11289005e00b815708ee045c0628ef3183503162fc81171c0a03141578a4282af045c0738197245e41d431b8cc4802f045c4a3801708ee3bca00bc157002e22bc63d88a682af055c9928e5f25e5055e1b581171392251a0a2c14511b10556817831905ca3fbc7348224828b256c0a288c2827b236c09e8acc822b3d1408a41519cca000208bc817022e00020a3d1a30896448a0a2c4dd0289050e8688094828330ac09ec0e7161900460088eb2827715e4196412f842a341208ac995122503ee02581b881f3117438640f181d603c402989b905a6001a078c0eb05ba03be19f898a818f03ac4b3409581d6205c00b89e101d6005c4eb8095018b0dbc189409581d6005c4bd82d7018a03ac00b80c701de205c54f80f9012a0fac07840f989f20aaa078c9a913661f844da40c585ae03ac0628b5d002e031c1b68817002e2a7c28c87251cce3fa433640ef80aa014c4ba40eb85b60002072c6370c91038e2849108818f215405a40c5802e144a055c499018902564ee80b48107070c07a405585e60152033c2f30105018609d82f0807f0bcc0a04017838603ea008c3550c05000600080171cbe004401f800711f62eac0338a2c807f000400b8e5f002200fc5e68bdf087e0064063403f89be136c515401180c202ac01f80010022))) (q (q (ReplayFast.packedGroup 6 0xbc4157800f102a0b540c480ab066e03c200bc81501aa3994110801703f207f40d78815058a14040708371032d06be00b81f903fa13240f58fd3005a1efc16182ee81ab005c178881503fa07e426491b903d60354054401785e20abc0d781ff099207ac0f4802d0f92026c00b8356835f0bc4157800f035206bc43b80b5040e079c37d8f871d11072e68981cb1b09081e0d787bb0f3e205415e82070f990bc640a8142857b0af43f842ef85de07f409b835685df132478281e881ab0354171810708ae0b44176c103058a3732171cf5303bd0b4e02f82368593017c0544207813e3cd20fbc363238a20bc8fc8755003e39ac10381f51da207da163c3e300560e8a000c00114f90b16000928a8247000409140b5800202d215ec001252d0aee00091c6857300048e942b780022682150c00112510a7e0008956852f00045444295800232d2149c001127d099e0008c4084c700044f4425d8002339212dc0011949091e0008af2848b00045d842418002315211bc001137908c60008c66845f0004637422b800225aa112c00111fd08860008bdc843300045f6421780022f8a10ac001165d08360008b908417000451941f38002294a0f8c001144107be0008b7283db00045c741e1800223aa0efc00119b506c60008a768347000466741a1800222b20cec00112b1065e0008c26832b000454341918002338a0c4c00113c5061e0008cac8307000449a417d80022f1a0b8c36f0a1a36e43b386b7230207d4318890082d34b34746416784ce09846f8411b9c1e09646fd40998132046c94441578a1e3be2057c0af141e02c450c40af815a02bc59341518142121a0a3cfbb13d6225a0a2c5391bb5033627780cc82870004404412f825e2b5c3068ade825f183c0b4412b9b5a045e304864f1cae393a089c423203903d62e880f51c7a0f2c70f40f5879e4bf2078c00116f903ae0008c9a818f0b4441f8e65001e0abc06384f31ef21ed4075845481df03bc5c4860f169503be306861316a103ae00782af001a002c2b740c78cea000406382d901d6003c1578e5f0b7e11cc5b380ef24fe47b2077c0010c82178407a40c7801e0abc41f857d0ade031c33a40eb907e003c157912d01d6056407880010226397c3149297001e0abc90182d901dd044e000800f055e3b3c88b81590df6480c16c8b670b3e4a2c07cc1031bbd03d69458dde81e3006c080842081df00045b3859f1bc103ae41f81e903ce1c243fe40c7817e3b3a060c0011611003e0078019a222440c33a400f818e003c40a8e5f1dee4174053813f0ce6006473280c115be2b745538ad7008618341a7917c818319cc82e813f1cbe03d463140198032031c339905d027e0b5472f8815001e03ac06080ef15aa03c407ac36f0086316a078c73b18e231642c58443215a3af42fb40ef95222c845a889db168d0306060836f119903ae16880188183248448c87b111e500f628887aa801f397c00c80c70ce6417409f82d5001e00f43bf8335067e2d6201ec335067e2d82007ce5f0ce6417409f82d5102a003c01e877f068d003e82e815902ca04fc77b82d51cbe19cc168800f06ba183c3bf90ad06de1d9c36f8e6d0dc2031443b8e6905c20bfc33f8293067e2caa007c00f215a1da434287670e0e0dbc31b8613216611ec32a91a509c20cfc1df8b6b16ee030404940c781a2000406384991361031e3cb800100320b5406380eb0f86268a075d11702b23b3c27f80191cbe12640f780eb056e21da075ce5f00320b440f78ecf222e056427f8499131246ec78c809d0339031e000833f1721006600c80c722062fdc06391030032205472f905d027e03ac077905d027e397c40a910306da4274021876b15ae31a436d80e706960af45fd8c5081df233448e836b008503ae00c80c7220619cc63140e9a4c21972063c7970002006406380d18002317a063c0c700bf000402f40c7a2222562062cbe50b6e16d45e740ab8002320200cc019102a02aa05cc00119b902ae0008019093219d44d88ecf033e214a054c0011291020e00080e7184d006600c8083015202e472f905d01562b1205cc0a90106006472f905d027e031405c801920ba04fc72f836f0efe2e7484e8eb7069102e605c8018818b2b8461840b99cca397c1ae80b9018a3062054c083003202a472f905d027e0344063905d027e397c00c850921521dfc3b3878b1561031e82e813f1cbe006406380d195662c4a063ce650032417409f8e5f06ba14241b692c300862bea054c0a90106397c00c80c701723342063c019018e417409f8e5f01ce142c3bf8388818f397c1ae8e65245e02e465f80c58c1e139c83040b9a0ba02ae09f877e8153006405488cb11b2397c46b850910e642a2054c083003202a472f905d121a04fc57040a98106006477b905d014e04fc72f850b015239941ae877f12a21e9447e40a986ba1dfc4a892c31279020e3cb8019803213f476a92a903d203040ac801b015619cc0418335067e301c7428b428107006405586731daa029c732850901062c7c0548ab8810702ac00c86731daa029c732808301ce0db400c80ab0ce6399485687670ed61db436d86bd066a07cc0c280b919062fc41a6929a8173039c15e8be0810714244ad890301061f72055c0010032399428480ab12b233b458e8c3b17de039c43040ab80024aa427e81e902b2) (ReplayFast.packedGroup 6 0x479c91786b7195e0cbc2738ecb18c2298496a81751fdd098e36e894704c60b44653922f181d0c761b78e5f0ce629842748353019242743b3876d0d3e1af492b818503a604fc0b7932106390d4e287846322ca05c48c5813f109224e21a8c31b08aa3dea1a6c1830697077c1a3d22f01610cd61a386b70ece0cd21a4c67302450d1e07583fd0d3e46345308e6d218e19cc8328c4d1cbe0cde1a080b4866b495c0c2836f2302427431880eb0667497464c4331811e20d2197cca7194236e465742638dba2f1211bc8b91d3e2932118ca0922b508ae74f8a69015a2f3a0f9c1c501690006000822b046e054c1314001800208c40f942bb857628a214cc0dd0b9e0a646a94323874215741cf431d9d2e313218dd08d2411020e04182c511550bc61688103058a375a055c0ab01520cd402f425f89d61f5412f40d185e23182041c0830181017e02f80d08627028c1ab4241a19602c20fec2b3016106a679a81fd03521a3a117cd43045e090469642ff8c6e1f3a0c7c18d031e2b8a17ec53126a10be63028f9685e3183c3098ce685df162487c42d389e2048a160c2c105a64cd45bb42d38b6e16d459342c1996e2cc42dd8b9285770a4414c914d015a297a15cc56d1f850ade64b85b917950a7e2f180351ce50a6674f914c852f24cc5318c9319423e646514231829a08c2135c5c3229102e609181070171099e3aa8e67244d073e1b18217039d097e2ec8e7b1efa41cc3a78766839f14340e7425d9cf6280a129c5d9167509163d389e484830f0c69b422f879e124a116c407044b085465b40cd88a2033210cc4cb1ffd085e28692c2838b360c68781c51b2d08562ec8c1684271334758420d8ffa3de2105cfe121cd02ce75a80b2832b440c86880b482ff118c235817e81e30f6c1da40b9802e0b740ca820b036202e479e80f084170b6c11041f780ee03aa0f8cc9f14c232649028c4483df129c37984d480ef415c0818ecd00ee415c16e89ab06862cea0f0c5111a6501de82b8077269244b43398017030a309461589f5147d01de82b81e103de308c83d905700ee191c5fe85890c72393c2cf807f066a3a445fb41ef83c207b682b8c0a83c3415c28884530c5e308a0e7c5b503ed072e79a84d5058616b48d5419d85a206720d0c2d117bd067619f8baa832f48a42168252832303145f340b1832e065414a819d01e206840e580b1067e064406841cb867e0b4a0d0c05f067e0ce4133419d852a0d0c078419585e2065a030c06106ad064618c8fee81630b4417790e51ede40fc8228ff5209a067495d80b10342072c10c819518c202b40e7815303224a9492582b88397439482681a11fea411481f81cb0b6e0aec1058245254a085c30a8cfb02a609ac6c741cba1ca41340d081cb067e09120e5d0e5209a06847fa9045207e3dbc2dc81cb045e0ae414b92a5015a09740a981cf9a8e09ac67741cb9fd60cfc12041a183da08542dc85b703de3fac10640b185a20bbc7fa903f21ca07840f6819d05a20bbc7b790e5208a3fd40e581cf207e078482682d7034208347f580b103dd0786689826b1bb9073e8728ff5208a40fc10a82b704be073c11682c11fc1068632b92bb1fea40fc87282130342097c14c81f083434aec7fa9045045a0b047f09197039e08aa0cec2d105de413487282d70342089414f81af0b6e3fac0ce41a185de0b5c0f082d11fea411481f90e504be08b416081cb1fc2073c0d040b188860ff42dc80b125590bc616b80a8853302b414c86d30eba3a6c05c42ef85ae0b22171c4430d350a5616a8197052704cc16a8673185504ce16a82d902662e6a121c2a11f9904ce16a82dd052a04cc48582430b6e195c14987550eba399c344886f0a823dec31780c90a2212fc856802285273a6c1a48a3f20ca2fda04bc09709a23dd2121c4ed06c2195c60b80b121d61d741498701019220cc287846307e61352099c361052a16dc16e82d50266243427182e30486232a171d349030a2dc44a3912d2272228419d8904848739349604133852a0b7416c82d50266090c17842bd9a26354c0848d6a8487040c2db86570b9e3bdc82e84f323760af4983802d013a026c1468c0b05c605fc8db82cd1f9e090a171c4f3001e3a5404281d5019218a403884ab094e1352121cde70ca63772099c2950cae0b7416c82d509de0b8c17782bd18163de406482f90c8e0bf477b905d001e0bfc321852d0a6a164c1218fe5062609f403a903710ee04cc1934313a47640aa17fc53b1fca3c6217ec2d505e20a5217cc65709de3de417ad08301910bc68cb8a3e85df13bc7a042e385aa0a542a082bd86c216dc437873f1cda41a461142a18a5a42f214ac2d518510a4e390834f0f6109e613c8ba30b76307a13cc5b70b6a2e62103ca2b0b6e29c20ffcf63155a16dc58141e99a1a2c020f3ca35202229ba0d7c8670ce60a4c11285b9053d068e0c6818f15d1035624b9212802f20540a1801704f2205406a912d016a44e419d82a081ab005c13c8373102a035415c85cf020e115c1718dca81ab035440a82d1032d035600b902501c20dcc13c8815052a02e41a581de802f205417882af001e062406a82f1055e003c00b81af235e45442808185102a068c05541af902a0bc4157800f0312005c05582f1055e063c0fe8501102a068e31e833320b61da43898ea10346419406840d5802e)) (q (ReplayFast.packedGroup 6 0x3a40798055048e04cc7bd405581d603a4288929f01d603a433981170166015453080b502fa325c8c68bcb05b232bc5b582ef0b3e07dc1a8893882fb02cc05a80eb0ce6045c02a8a610ff245b40be82bb0192060c0c3892f05a247141338906830f045c02a8a6122da0aec0c180b3016a49c416c8b630b3e0cc20c1c05514c2252c9388c9482fb03ac074867300aa29840fb9057063631840f886ff097e0b9491840f382fa045c02a8a6101e645fc0c18c9324e2463449982db1785060e07480eb0a224a7a0bec0eb0ce6045c059805514c22754651864d17960b641a18b6a81d303ac33980f3022e015453080e90ff2327a074cc4501d619cc0be80e900aa298464f81830e2231ca0c1c05514c2327c1b180b30d46428486489d082fb03a40be805514c21c440758673030e060c64b418781d619cc08b805514c2463413182db1795060e07586730166275436e8247195105f6074811701d602cc02a8a6118e6060c09f8e970ce605f20c1c31b01d231cc07580b300aa2984739862102e205f635189d481d32bd40748af700aa29840be8abf05ae23448cb8eba82fb03a457b805514c205f446891971556060c63983392171060e0748af700aa29848cb8aab016625dc08b87f915a21e6c1a18a9482fb015453080e915ee0b7416d8a951e7a2aaa08bc0eb0ce605f40c1818715da03cc08b86a91cd61a7c075805514c218ac0b8835d1891061e0be80f3022e1a7c02a8a6103062fa4577835d188d060e0be80f3022e1a7c626835d15ed05f6079817d22720cec639417d81d61aa473381f1248607b4354870f01d607c49a4818501c601540be84ed09de0a5a0bec0eb1e8203ac288929f026711540fb8d50822f1acc3b080eb00aa29843398ea7193d03ce4e780b3816603a633980ea816702cc63980f3225a07c40748187195e14449a481f7030a416c3b4871301c6328c887862e81d303cc89681f1016631cc02a8a6106c613ac0998511269206141b4909d01d227d40c187671cda453c08b8bc9178605f415b4117a5220b642cf811683e303240fb8ca683070154530909d13ea1ec43b38e6d1d363254650817d8a8218ba099c05514c244b40598c7303be04cc953825a81e702cc079817d030e0c7464b417d81e619d40598c7300aa298418d850f253e2bac85081710ece441464940f3993e02cc079413385e205f2079c05514c20d8c639831b0cea03cc57a8f9921d623443aa82d71cce4372079c05514c242840f881710ece441465040b3826603ac339907b030603cc0598af7179632bc16d82d1127248bc60a40b3816601545308aab15ea0b6c7cc88d081670154530871103e221640598c6083e30dbc7cc81ce83070154530884d192e2bac0598711188503ce14880f3056e015453085c90532451c16b8c1481e701540798a60826703ac02a8a6109de19cc2a0907b1ef204cc08382d70306303c42b8af1194e097c6544183a0ee18dc84e8ddb0ece0bf4763857b193e39b402a8a611d261bfc91e413389de15047bc907b0ce6015453084150c6e376c17e8ec7193e04cc4688af5232e2aac16c8a950b160b4457a8abf0af6263a099c05514c21c441b781f080ab0a4c27e90d1030601540078673019215047bc4055939e01540c18673193d015602a81830526091c36e86e280ab060c77b80a70526399400b8aab065e2bbc8328ad10c1e015457a93790265015600b906515a20a4c7328aab21a2234404792a500a90cbe0c18017052639945558ef7014e18342718343152a2bd43308132863b0c6c123c50f253d060e0ef8017052643440c18347048d0a4e64e80eb065e0a4c1aa831d06660cd4863928f122e411c5d343338eaa005c5768e671cd60c741498673065e42b492b8e7b230206143188333069a173c82382d1120d0c761aa8017065e13cc74a80b5063a2bac19a8e6d06b90c761aa9065063a13cc74a80b50526005c197835b208e2344499907f06b90d6e1aa9065063a13cc74a80b505263bdc0538017065e0d6c3ae8e6d0da60d744688aab06c2432c866435d8d46127c639435ba18e19643068bc286ab0a4c339832f1272411c1a9c5cf1ba90d3631486271bcd0a4e77b80a7002e19cc1978107052632441a68af704c60d4c31486271bce0ab42e74353865e19cc00b8ef7014e0a4c648834d020e13cc74a82d5016a2dac2cf82ef06a3023c0318d10869b041c00b84e7069a431c32c928f0c1a0d441688bc286a341941318ad0869b110c3ae868921361e1219ac335063a419486c8c42866b1964765860d18864194649429385262bac9178c088527041c221889f182a2afc2738263181a183432c875d0d12426c1498b36865f19cc15b9047002e0cbc2da892f15d648bc1688c08865f005c49c8af7245e0d4a15bc2b70b6a16dc5df431d89c6139c649426384c619cc1a64263869a0cd41fe832f1272139c1a8831d016a098c287846302e2462c53087551d96419448b435385a23052197c32f069a0cd41fe8353172e2f2c5e485cf0b6a0d4418e82d5016a2c9404791d486a70d4c1688c1286a70d34276833507fa0d4418e80b504c6143c231918b0d521cf43aa835506a64a3c64f435587fa0b4496a8fef182a05d49388a6086a7110c6268bf30b6a0b5484d8b44865f143419a834d07fa0d4418e80b504c6143c231918b0ce61d5436e84ed08e2) (ReplayFast.packedGroup 6 0x80c2b680410b461b24366852b1fbd01be2878f0e80a7040407f805126910036029800d0176025c04a8f3d00a6003404a858b023a02ec2db806f00ee025c0a18125023e04a440d8a02825301bc04a811d067e419462741259742183427187550cc2399c0538ef704b9047e40d8b04823b014c00680bb012e02541b090eb0eba1a242db86d32196176410440bb80de0b6c5e68095001a162c16d805300ee025c2da881b155d02561a482db05ba01bc1608053001a01dc04b8143012a02ec1b082812196029c77b811d13ee0d6454b411d86c21f5410b84eb143102ee36786d31cce1d748638e7b152d025616d82dd165101be029800d00ee025c16e82db020e43440378095145a2a343fa825e812b01bc16d805321a20d540a1800d00ee025c16e85b706da176436085f10306055c50d8e9b09d61d543ea8e67244e2a72037c053001a01bc2db82db00ee025c16e82d70b16206c11f406f85b6014c868800d00ee025c0838a2d155e203412f4053812e0d24029818500de02547be408185fa0c1a037c349001a01dc586405386920b745c08349001a01dc586834905b62f8400680971cf61dac36d876706da014c0408349050208041af90db0cfe08d417083271909014e1a4805321a229ea029c34905ba2e041a4800d00ee025c16d8053145a28341538a7080a7025c1b6834905b6173c0408143001a01dc16e82d71dee014c08e812500de07fc73d876b0db6341c11a90db21fa2f5a037c2650b0e15cc40d81d500de3e32040c00d0bb2025a037cd150392366a029c0bb0286417416e82d705b64aec7fb87d324750036006834919bd003689a800d196e025c14085bb218e1d74369835902860d8414d80a71dee29e2006c129028613bc6a880531ef2434404b82dd05b62dfc006836d17be335c5858a790502427431b835f04c61d9c3b483390cfe1a1464186550ce6182417b8cdf18c23ae48448cd0801b0b5c16e800d16fe03840a18d5100a60b6c040812d042607543f9835b06a100360a18d5100a6025c16e82db16fe003403780811df2084c280835b17be33d415a837080df167c1318d7a801b04a416b800d0972047408f82dd028613bc6a880531ef243440a3819500de4dac44b8181054a3cd20cac59f076603a20a3cfb703a904a60a184ef1aa23d02029c9e505ba014a04bc2dd05ae0b6c0a1867302522d045d18c3d012e098c0a38c310c1a2e840f1875b186e1a1432a86310c720d0c19f8c0513661844630414785ae050c3398129187a0b6c5d183611aa23dec61b819515960dbc3d88cb721a2051a0cac129028635442768f40828f291c2758f7b186e18dc5658365230241842d887670c121a7c0a34097832a43440ab8c3703c630c40f080970b620d920f1c36117423adc10a419586c2354465b90c70eaa399c0ca8c310c1a085461b850f23e2291c0f1813f029a4dac05a4215a15a2dc45658185269106560f08f7b159642b461b412985ae050c3398c2b00ee0b740a182d706ea04a4547833f15760d0c0ca412982860dd477b812905ae0b6c868827909e60b741b78b9b06c20ddc10a87b11ef21c8a1bbd2c11bd6139c2c58b3886eb0b6c16b8b9b00ee0b7416b85b706ea2a3c4fd858b1d361d7434480230be10dd616b837509d628fa1bac2dd05ae2cec16d83550b6e197c3aa8e6705ae0cfc8508a3f17fa1c445fb4365986e2b2c523934521590ad62ec8b7f06ca057c15a43658bb22dfc19f8c60847f2a64557802315860a041b685f10e7a1cfc73386d71db619ac1b290db047e18c457182351e2a2b521b9c34112350dae36e80c886d314f498686ea86bb46f47f2843086b73fe433e91611dc10d661af90f486ab0d8c1b08a2c86a3341c82a8f708473040c15980470ace08e436586f5062212643a1434d896a0f6c106434787b60f5c80043358c6e393a199c2fd1f410cbe1978dd2866336ec15c8dc6865f370c1498dba863b143c10c877704190c6e1dd838a86230eec1d540558b1a0152177c3cd00a90b4e21e8054858f112402a42bb8796015215cc3c900a90ade1e3805485570f1402a42998786015214bc3c100a90a4e1df805484cf0ef402a42638b1e015211fc359047d010602082b8824719cc091425b894e1802123c553058d01de03b80b8846f045c3334231800611d209ec2192351045608a813c8073118c5fc8f8b033600e20a3c219028d05160a28d9682673abc26a40cb9532039c59d406580ca0152021c9e51dee02d40998673089a01540218e650196005c4bd899b1152279c28685b720b23af4437413393ca3bdc05a80cb09e608c40998055046e1124454423789e608c405a813300aa19cc7bd89e51cca266c4f389df0b1216dc27187c48463010c18882aa8087279477b80b50196417405389c3008608be33989e68087005c4bd836f0a1a02d4732899b027e0d842db86d113560b544c5833f137205d41c689df108a010c0da82ae83d307fc0f441f78ede3de202dc58300b6143c77641f3846208da0f8c647025506e60258737037107b60eb8e890169074602a84af1d8e27b20c3c1d103e5060e2c48054820b3674698400d8026003408240f581ea0fc402a417d88760152099c44d1ef1048e09182c8822f0b4c27882c881e7134c23586b9003503ae785856508323c3a034c06900a903a61f7822f00a902ce4f6805581d6)))) (q (q (q (ReplayFast.packedGroup 6 0x246a06ad12d227202d405cc33b124902de1b781ce80bf3dec28781a726763e2c0ea857f01e101164a188c5016e240a01dc04b0089005688180c68003038416c8017001a02a4084803b00be000406a80e105aa0b2416281030172361c8e88fcb0029042607080d5002e0034000819f05e23a3c0fc84d105aa0b1408190430ee602e2070c00d05e206a206ac2f1044216c400b800d036202a41af80ad01aa06240cf81f901c2042436a824082131ac434581db23de044206ac017001a06c41af85b1015202b406a86af0da6090206ac1b100be36a205cc0a903be115c7a98dcc8003005c0ef80b9059200040cf81f901620acc1ff403ba27201da000c1df01720b2400b80910002360a010c0a905ca0084287803b011a406c2768463024502361728cf11fdd00ee05480210a1e19cc172803b011a0b4416c815f01aa0d144c683ed08c611a40268109191903569348f1525e206d425683ed0c3a4acc7f7408d8152008428782e5011a057c00e827304ee49a478a87351fde0c2c25384890245023605486730b9e219c010803b05ca023416a8f0105ca49a478a92f1036a12b406a83ec811b040c7268e50807702a433982e5042a02342e788670076052c780834504e2097a046c21505a20b6419783450295008601081ed1fde0b9413a8da124250086054867305ca008410a8057023e023401dc5cf10ce00ea046c057042a0b6405990fb011a0134934411f9e164c6a02bc3b702950086054808905ca015c276852706ae3f9c0ba815f023e09dc010417581ea0f9c027810902ea0b7c30e837c82eb009c042813384e24782084c2d105b218746b940578152015c16c815f05a20b941ab8da1050a0a1c8e7805309161cdc08484d50bfa120c80c41098a4a03d440990372019015e17280a906ae015c0108109239609dc13a826d24d23c541dc83ed07de406c2408525024708d4099410984460bf415f82de80af0b941ab848b023e0424296852f05fa403419482bf100e015c128820f04e208d402d83ec823f057c13989551e29042617283570ce6042419482bf05be09c477483ec82133e5c77185810afe05bc0b1848324d20fb41f381b90a4a072a04ac2e51e6a3e4c04d91ba81130254054905d02ea005c46a893b128a14341b7808902462532044c4e10c1a19bc3b38e6d0111025672680a9220602d416a834311cd0226842894a80d7143c231859107c218ba02fc05f0361011627680891ee63d6a020c59f003a165a01dce211c920a4c7184021a39e3cd200ec2731d86155408f801d1b46154c2a885950a5a151412b8021076a3cdc783822f007638040208d79008a358a020c0411c8100ee3648f0904360bec6e74021823e154c2ca827b047900762e08273012a15542a9854f0aa21654296825700d61a5477a8f07007600846ec8da51b2e40cc00e402199ee34840108d3c80d716542a98096803b0074035854a812b165404a85c10aa614b479b80979a1e36ec14b8dc2812b35a42ca810708b2115427785530aa214bc2e08096804315146948d1b1a72008404a8ec31a75025e0948ddb1a1e36ec08482971a9e370c04b84a3265108f670c8d31052e38a20bec4a320e1047e2ca817d023e32dc169800d1295047e0be85530b2a14b4006894b023e08f41da8d091e6e04346ba423d8aa6047c2ca827b1a120aac6db411f8b2a099c15d854f0aa610dc0be83fd0aaa15442968545047a047c13d8d18847b0aec0ef83b507621afc78385e319a208f463086131a7908f611b926919be320c3068d25062a340a08fc02104ae09ec08f82fb0a96318436282370de2337c306823c82fb00342ca817d058e24ec2ca82c70a9e154c21b80a909de3e3c29442819dd209a212ec25d197216e45f042078b56121c296820700163bd20e2d27b00b2071208fc11f1c5a34d414b8e1c84f30b9485f9213039a48e2132c50f1dbe401c444425f9a7238841778e4884bb16dc2da8bcc847f417c65b423586261352117cda3263e0084693411f823e385c1558d2a823f0aec08f41d193a6129c25681d0840f14bc1cb83fa83cf079c51685b9040d085e0a6814f13f9050e13a8fee822f050c27684ef073a045a10ac2e525d6167c763816984e63c5208bc4ed022e0b94104859f02d209dc18542098a4e0cc46e9420385ca49a418681d502d63da20a5d2691f7a3c520a1c1430591017e0a5805e82c3050c05440778312279403b934912f605844cd8201840200344544201a45e0b444d54161831201dc4f081610086259c4f2820113ce3a6c275875f0d62446c16b88a8840319cc0c44161a69225ec28589e513561e9c1b89349001a05820d4cfd1016101de0c489e1001a279445482010406266c03b87551cce0b4492189aa80ef19cc4f3804312ce13ac28887371d9626e41688077208606a2101c67313ce010c4b389e51d36010c4b380ad13ca19cc4f387550eba399c369871f069e4272100c00d1152010c4b38185049225ec100899b015a010c4b392570d6e1a7c8b6822e8403279416881030f4e05846b64077837646bc03b851122a107fe20c8486827304e48cd41e39afe359424d8d7683c33c4c4158f54832b274c0954147a59a04aa096cddb0253193c6ec41259bb619446e9400f801e0aba04bc09d012d047e69782671a69047672782931c4902ee1978035098d025e20d83fa812b) (ReplayFast.packedGroup 6 0x2ea157c00d01160f6c6e14121829600340a4819d08c61714247826b0242022a153c14b001a0a9c0ce85c51ff50a9e123800d054a00ac71782af1b160734139821907c23a2c15342af8296003415282471c5e00ac09f91eb04363cbc153c6531c690a96015804f07ae022a06bc0d701ba027412a429f896a15d40a5836683ef154c0fb429b81b63ab2147c14b0082045c6f1420d88c609aa070c041022e2e2a063c1b101ce036c070829f033a031c1478e61008212dc1f481d5077204b2070c1b1033a031c14780f5039a08347ce85a0818f031c2ab829b0362039c0ce9115084e075a063c1d703a606c406d819d01c2039c14f829307ce031a14dc1d70362036c073829b053f39847e2808500810a6e0d880e7033a18a40eb81d301b6038410483e7052712b4095428f806a0a3a146ce8b0255051e2bf8146818f031c70c8e150532387a063c0c71c520a4c71e40c784ce0ae47174001818e000200ac015000109961328000807700ec000406b80d60002104c20900010a1e1a38000850b4cec0004279869a000213bc35b000109ce444800084d71644000406f80de0002029c0530001016e02d8000827b04f4000415782ae0002021c043000106e60dc800084bf3b8400042558cfa0002128c29f00010906191800084734294000420d841a000211bd1f1000107de0fb8000843308640004213842600020b8c171000108be8558000807b00f400040cd819a0002111c7410001088692e800084373be40004203912e00020fec7f700010026004800083d7178c00041dfa52200020e7d3490001072e9a7800083931cdc00041b19ef200020d4cef70001067e83d8000833b3dec00041899eea00020bac76f0001059e7b5800082c33d0400041598c5e00020aacee50001052e2878000829313b4000413b8a22000208fc6730001046e2268000822714a4000410d8a4e0002084c5250001041e279800081cf13c400040db89de0002067d28d000103064a588b301aa23ba05fc7b3091902ce82e80008163044468740ab87da02ca053ced306350256448800080cf39847e2400182c20d2c0608107000202aa008c01101a2019c0838063011e343a033c0b11dee029c031829511260b540334081a06633fa008c08100220b44033c01700cd020605880d11dee004415482a305a2029c279905d00c6020c00b808120ca02547bc8fcf1a1e0f942d04095820e0324073885d0f5e0b9417e92ec810302c400882d11dee029c0318083020e020404a80c901ce217204ac0b101a23bdc00880a709e6018c7bc850f019e10dc08c918b0d31020605880d100863bdc00880bf05b2417401684f300c6020c0408f79019e210c44483db1a1d020608380c91a1e0634083861d1b2d004605880d100863bdc053905d00c6020c0838017012a032406d8109031a039c14a82df0102043482e8ef7005a0042086c02d19fa04c47ac8f4f09ca224492d4081802e0202084c0b101b6020c04a80d10086417400b8109021a02068328080821b043408d40119fe6498c215861d065a43043a18010821b0cf456a40818f5e0b94040410985aa019a073c0e70bd2468a06dc11f012b02c4068905d1dee00b42798083020e005c7bc850f02ae3c942e7864b01b6496c04d809509aa0d5c77d84692046042416f828b059e3b0c75f874d0255042616a82950206375c14689b7059a039c7aa40d18162417477b802d09e6020c08380152206397c0078f7902b2143c792811302ae192c0868109034e0d341f283e107b602140d386290c0e173c08382df1ede09542b187bd25463acc06880a90582384472c82391c75034608382df0b9e03bc068819d0ce21cec2dc865a821b003c016810c8243073411341138a1e3a9403f811319d2026c305801b03aa013c2e0832e80c7020c0318674821b3c948dd809b0219018e0318043020e017400784f31ef204242928ef720ba00b400a910303aa182c04d802d020e3c94086cce909a9018e279905d1dee041c00b81c300c6019408681210a1e055c08888951df6002c92d8f9305a20b640f790230196049e6ed864f1add0486086811f8c8e020c08382f482370d04548410d80ca018c0e1905d1dee041c00b81110ffe35a40868dc7089a046c7ac925b05a20b64065411b9dee41740168843013a02562878ef720ba00b427984d5012a05fa088c1c91b2d04267d1800e816319d4041c0830ce6041c05882b3002e0402041c67303fa19cc00b808281c315646e240c788d6222202fc67500fe069c0ea8f5722ca017c039807b010a35cc19582eb05be031c0c040a982ce046a03fc0a900fe003422c40a980fe04240d3850f0a4e3e8c7a3916521262224013811109a602f40f58113065e167c00e81170276165a03fc1a7023e12d403f811701d101fe0d3831d01c201fc054811f034e12d408481df022e0b1c72140e181c2069c18e411f834e3d1c7d141178b3e00747634109822e19cc02f81a70c5207540849164822f003408b80b108b20acc176411781520b1c0ef4111834e40142878f470962134c08b8f7922ca05ac08884b50c7e052408f807f08aa080c1358236823f4cdc934411185ca39a48bd81550036049c09082788213069c7a384b5063249a4138922a81e3252c06ac93b06c643ac3aa8e6701aa02dc46a40d581524d2406a894720b62494010819f066e)) (q (ReplayFast.packedGroup 6 0x7e31b8722800f0064179847102de039472e813d03a609fc748819300e604dc7fd8d1707ca09041068415007a0a4416880070f1a46b432386a103923cfc1ab83030c6e040c72a801f1c12077c1308b7e803f36446b08e271bfa007c05341df8b16094a01ed0e30d4200f416f413781ca064c748816f03a639740a48161036204dc87192ff0d4104de072827f1cba3a44039816f043209ac2d481490922188c14b81b102c20a1c0e982d1000e040c8d686470d42161409b87e4823b39843f285ce81cb0acc072816f1d2208dc08e8109083211fc13a9214823b3a4415980d10eca04740fb403981de00e20a1c2051ba50476072816f1d2209ec11b40e582de09ac10c8e910b823a440b781d300960904072820d0eca003420a811d0286070208ec1df055503960b7820d1d221d94006841523d600a47f78647023a1524072805504b10ace0068455029205bc10c92df04d600ac748413d823604f20c7c18f1f490abe0068414808b01141578e9f015a29c2157c0451d3e2f5a155c63702390a66231828f0531087608182cb0391029e2a680a704390a5e0a4816f25a508de00681d7005647aa0fbc2971b8506867c78112821703a41f4803503ed039e00680dc81c7039c0d840b7823e10dc0718237016e02d415382ab1296337c5858a79109e17240d08c28816f08dc071810b055e110c4a688d5016e22fa157c10b046e038c4a58cdf161629e41b1916b0d5239ac157862b01910abe66f810b14f208dc5858171055d042e11b810b161610dc08381b106d5042e083823701c610dc221894d11aa139c08581b1019108de11b80b5027610dc00b8159055f038c1558416846f038c21b82a7033e44b432382ab15cd042e0448a3d1235038e65b8cb9086e042c09d8017039e0564533818519620d8c8348be90eaa02d4387912d01c60322085c93b197210dc57c810b02960abc11b8a66855f465c5e6922f05a2305a085caf91972032449d843724de1b74856810b016a1d9c153869f22da299a155c443129a035606a88be854f08e40074217842e2c120a6c14d13f90a7e04891951e650a6607a811b047909060a481631cb501b60368b04832b428c0ca8f1a840f341c0658d6c82fb0b44006810081e3236c07888b0800712a40be857f20e2081c77a8003048105f606d841902f9081e1038f0c823b047471b42979ba60a646e3428b8aee01020a0ce330282388a144d269006d09ce29e8f2c84cf003422a42598c6e047471c423d9a1e374c1778dba840b343c15b8dc2836717645bf41af829605247b94121847a048469482671a59050614b8d3a812f167c0a0827b012d065674892cc8283167c13d81d7001a047c2ba803525d207f40d980c8824308f415582bb1c29034603c83a70296036c10d80bb08c6123c14280ef03f902160a5800d0436047c02f808505be00547ee80c080d7021405e83e10242091c0a5811f0436003416885cf00d6252c0d780d1003203042c58e4881a318a43618e5280d7021405e83e102420344057824700f6182c14482d1039a01ac08f808506ae050481a862d032905060a08199905604920a0c12b061e4102057c085015e02f2068c07b00f20e9c0d3916501a200041be8180817b091c03d8079074e052c10c84b1034e0a7a057c3e1024201ec0398079074e052c000827303a6043440184d3051202bc1458f3501a202f2057c1d3010a0f84090807b015e03440cc40af84f202141f08121054d029641585a0808f073405d807b0c1601e41d38247053e44b40a5811f010a003415784af08d2011c76186250255011e1d3814b095e11a47d580b3086e047c10d849902820acc168828901ba029406e812b0c4a404c2af80af0ad63c5c02383110dee1b348188339040902be6af8df91c1a096405741418202093c15a80cb2332050409584b7057219c42da8225223e0ce457142b582023c4a157c0bb054f047c41582470b410a7e0a5811304320f9c0ba89d3095d091e0428079074e052c1f28219056902ee7c480bb00f20e9c19740ef8296182c253829a817700ac1d18e8b048e01fc0ca4079817603bc0428079001a0a0c1238e8b0b410a0e0ce846308aa088e20c822281df03bc05d8283010a4144092428381de02ec104c085065d03be13d80bb854e0a7c05d80ef0412371c10980c704aa375420285ef196d08261538dba81df0a9c1048dbd053e02ec10c814b01de3ebc15784ae81df3ebc0a5829f0176044c0738219054e048425784b11be60c9441681cd1bfe385c187825901dd08260a5829f01760a9c10c820905060f7415ac4af0962069c91f42af8aaa3e82141c2af07ce01ec0a5811301ce048400682b5242e074c30584ad057e04ac2af862d050640d215fc21302020ae616f82a90d710ad615790210b410abe1f383ad00f6052c08980e7018e08e409082af034e459402f82790c7e066419083190c52158c3de419983324bc40c042af818e0f9c1098255056a12b410982550296044c073821904ca0ae46fa8e0704b20aba15cce471e46380c6cf831516be2d542da8b60855f0abc5b642b5843209940638e3d1bea381c7278e4904b20c5c34842af880a3772104c29f01760a9c0a5811300fe0abc7d78208855f08640a584af1f6a0cba14fc2a70096013c039807f053e0cba05dc2af004e074c05d84ad1f5e049205dc5c100f6) (ReplayFast.packedGroup 6 0x20147f98eb30f7a047c150405b801e095c006808f00b200a41f38c891fe60b447fc8dae80b3003408d808e809f0f8c01bc00d011d00a6007802900be0e3c12b8059009e00dc0d4821b02963bb40e28076806f095c014804f00b6017c02c8583006d017e014804f0236084c0aa405b8aee0f547e28166806f00dc134404f80c2017c014811b04ae003c02d804f07ae497c1a4822f02ae090c7c7405b80c200dc014821b00b609a2030c0290aee095c2cc83d50236153c030405f80be00a408d82ad00c33e3c10d405f84ae016401b802907aa036c06980c3083e0a040a583af0ced00de12b8029006e046c06d857707aa15542a183f50a46458412f4037806e00a2017c11b005e059a01bc00f0236095c0ab821300ee09dc02f80f51d1200dc1808da080bf046c13b804f07ae0334959402f805e035a014c28b0d7e095c0309247009e00a402f40618516019c1d38257001a018403c808e80c30184145823c80cf1d9435f826880c3095c79d800d04ae016435f826900c2106412b81cb006e01bc12b8059076640ec20a800f0392015c03b80691a6e33fc02a81a280c3095c03080670ac23fdc10140678d7e095c02c826880c3095c02c86bf22ce09a202fc00d0115016600682a4808b0fa40904035a4f63ec2019c5cf198208ac0628d52803b003405b401580360fdc22a400f802a003c08f803304f6007409483331bb5007600e90a30aa2001c3124033823e00542d0812505f23e5c00392cc805b036c089401981b604ec0e484d500720182007c00f003200540ea903b0156075c73185a0801f0054006800f003200cc07480ab023604240868f3903ae075401a8131008a06041c9802d04660b643f64047806a07240a88008805b006401980ab03ae0054006800f03aa04c401a80e9023604240868f39008a0604240811f03e2024c24381231f7e0274051831f208201c4158827d0059011600a800720360e94185808d0a5e0ba442383fb0392002c0e040418a764a6201cc00d013e0b0c0294033802a3ba4006800f0032075c0ea813100b20ee401980db0236058407a823103820e3c78a8180806700540ea80591dda14d429b83b903ae04c408f8ee9003200cc07a8109021a00e40e081c9108e135423780070f5a40b4980403980323c54302812a8067075400680b7077200641e98e44803b14c49074019803a005400680190082047c0cf801500720034007811702360114080833305b203742e781030066097411f4045802a15d416a82fd0b31010600a8646807315d400a811f022e191c17e864307d23e8429d800d03ae0b6401a880f02ea0b5478c835d016e371a019c0471ca100762bb801501da075200cd0830829005600a8019051e038402084a5012d006600a811f00320524003819d08c60f641ef80bf019e17ec0f54019801a005412381570b0e047c89681d7016e00640ca8067007215d42bc804502ca00cc95b8071005a0b4400e4045802a00e42ba8579023e055c00c8067048e06540229003005a01c2022c015007215d408f81570032019c1238195016e161c89682d102fa011201cc11f002a055c00c8067048e065405b81d5034e161c89685990a6200e4168817d0c8a01160388127022a21ac2da8c1711022be201cc015003216642aa8531048e07540d38197023e055c0338195005a1914038402d9a0e0b0200ec01d129603c4726911e803b040c1038d07014d00660ab811f00320b642e7401985b2005400e8157048e02dc0ea811f225a006412d84690c4a01c40f48587052a220411f40198072005412381d50336075c0ab814b008a03740168f2500320792022c11f002a00e41ec80cf0b26091c0eb81d50336069c0c2813f02ae44b40a581a90c8a011429d83fb000a028c8db8180808b06a43228ec500be079c0f4836f0a1a135499881f509ae01140ee405f85aa39440808047857a393201cc157002a091c0eb80b703aa061408f912d0472031c08583d500720b640738e3f03d23df416a822c8073005412381d5034e055c0eb80b70432042c2bb8039095a031c11c811f225a3f8c0ca80c100e20b04168817d0196029c6bc403984ae166413285551a3d005608f803900da02ec01c800d008e005408380d1237606a404d80b3039a15f400c814b1e86047c02f40478072047c023807f00bf017c0d380af00d5011e01c811f008e01b603c83a70296052400384631faa0a140e68750808f00e403c83a7017a082401c80e5008e01ae0358084808f00e403c83a701a2003408f912d00e6026406e82a905a2093c0f0811510d601b4065860d0b1602a4023882b096901ce01c80e500f601cc03c83a7001a047c89680ef05a2040407980a5019d03be01c800d00d60b7a072c0bb007102f6068877b07c202f2053c22516fe06cc2da8c2a807300e400380a6807300e40ea81d70262003408f814b0c5203940d482a7002a059479281e504b604aa072c6290262060401a8293015500e607281d5034a075c098814b10ee055c077816d007103be0c080350479029e0eb81d5034a10240b581a7026e029c0ab80ef051904de0a580ab01ea1294256810d0256408c11a40e583aa069c0eb80a7015612b40959023094a06940a58149046a0932053c1d5034e075c24580350256129c053814902de41040ea860b029608d2053c03513a60e9201ec16902bd))) (q (q (ReplayFast.packedGroup 6 0x27e00281c905a2014a04bc3e10119025613a80b8809f060c6e9402f805e0254027801114f10256007801512cd013e01780110686286c0568294805f025401780cf023e013c5f0809706be003c4f38cdf01d61b74061846305aa028c5c086990d52027c0ed8b3d003900be08f804f001e279c66f802f0129013e00780cf014e092c0278c6106761c44641404f819e003c053811f012a02940588bcd009e00be01786dd0185029e4cd80a513c9025608f800f019e076406980ef014e025c35980950ec2419c4f3815d0186055c0738d4e81df266c5f48be081a733445ec80a519a5025635786b30d3a1d8404a836320d2334474d8bd8812b337c4f38be100ca034c04b8094819f047c00780ef13ca337c36e8be9019e0aba077c11f01de0b4407540ef801e0802075c0ad01d503b610f830881d730ac36e8be9184a05c461140cf82e23342066c35f019901a625280e50355016e1fc808e80ab04e40674009801201a2017c05500b50036006802e806700cc02d4035801a00d2023c009008d03a6006827281cb002414d40e1801a06ba041c08300b500ee006800900750376004822680a7003402940d9801203aa06bc00d268d0356004812281a70b1c02d406580ca016a068c00d03e50336171805a810f003404340cb82b6016a064c00d10c9031e006842a818b003482140c3801a0322060c00d11f102fe006861c817b003496b40bb801a08ea05cc00d256502de00692b481633e6402d40af80124992056d22f00b502a6006800922a1029e8bc805a814b465c02d40a38012462a04fd13b00b502760068ff2813700242594097815a016a04ac11900b5024e00680fe811f002426a40898012044a02fc00900bd01b6006859f001e01b2008c01100b7003408f894d001a016c00780b5011e02241b9408f801a016c06a894a811b00240ac4085801a021203fc0090435017e1d9903b03f5016e02f805a80d706d4900405f801200344a5806b008a086c02f406d85aa2192035c00d001e22a4006894b02ae017e0c1805f001a0dca02fc2151ba5016e006894b00d6016c0078157030601b402f8ddb0c7201fc452405f801a045c02f8d9880db00240068f85011a18e46ed81171f7a01b401d8142811b0034492406d822e274c7de83a3065d01ae006800f039e047c00b85cd02ae022c0358ddb022e096c7de81f704460cba035c00d00da18e4035892d17d22292045c009001a00ec1418298810b06bc14c407f801a02e2031c0090311016e00685cc8063002400680310852036202cc577028d013e08d8786809305244054043801e013a020c00f0f5d008e02c80488043003c122401b801e128200ac00f0085002e00481490082120c8254009801a052c20a814b008a1b74006800902762352004c109001200540a58045031a061409d86371bb61d0c17e800b1616375c02d80231f4208448bd401582964382004c14b21c20034007814b027600246cb8249002a33cc087801106d20b6416882a30552032c1058d06802b0034007814b027614f403780fb05b2004c1758ff305aa0ca4005820f06ad002e0a587e2801300340a5800f027601740318d970492002408782e51f260da2004c06302960114007813b0a7a3db40df40078292001c0a58463033a0024010807f09aa00540ab801b001607bc5fc401b82623bec00d80a10391005600684630292052c26a8131010a2fe400a40858296274c0e881ff074101fe0ce814b08c608340a484d5083207b2010c00d02ee08341ca82828013118c0a5814905ca08d4421817302ee07b2001c0030292419400380451a1e0024744813102ee01dc7ac87af09ca002c028807b00fe0254010407f842a050a010c00d05ca008406c81230212043a03dc4650902190c2ba80aa80ef072401c8f34801301140dd8f5b235e00240df400380ee000c0588044800701dc1108285033a01e40708003047901e60ce828508c6052c0a4815707a6061c0f58305024501de0068007029201dc14281af07b606c203bc00d082a420c039c00d000e191c93482e51f8216047f9853b045101c6012814c80df003411d80fa80db003431c892680d700347ec4069801a05242318d8080cf052c07b87bf03563c9a030c07d00ea006a02ac00d08c6070c0328183035e0a3c69b4045801e01da014c46704d500960a7815312b9007e06d806102360584007806700c20094014811b008a0e4402a809500ee095c6d5806904ae01142a985990a6a452c7d08ddb1bae047c19681050222152400f85eb05a2063c2e58d0080d3095c03b81bb02be3d3c744406782ae01863638055804a00a4055825700aa0b447fc8f7080ab009401480e90236003c03089e5048a015407c4061804a00a4074811b00d2098c69b405f915224940c588d4809f1594731829e805b073c0e480512439009606d800f04ae0164016800d0476009439c81b1037207e2016c257001e0094027802d00b2040c02dcdd31bae17b46e3402d801a003c0168257047603ec012886b009e00dc01480591912021c39c83e7023e03240f18daf0512191a027c2570052003c016804f1f42003411d841501f60512027c257001e013c02c80db0a9e0682016c14b04ae003c02c802c804b0094007825700b2036c0b04025801a003c12b80fd00b6095c007804f001a023c02c82d10426055412a80250a9e) (ReplayFast.packedGroup 5 0x440bc403f8046009400980359a2e0232018c02b005a49a402680bc805b429c0154029805e02cc00f8b050026047c0e1802c804b00bc01280b3003e2c14009811f038600a4016c12f00e23632014c0250026429c00f81c30176466c0e38025838602ec013801102f5004e0e18025005200b400980bb001200c405f802702f6021c0419269105500c60e1802900260024012802d023e3b8c2af8fef1055004e017802d004600a401285fb003e070c08f80310c46419401d801302c60b9c14e915701da173c01a403b88c6052403a80610076016c2a1403b875a19040db828480630044012811f1dc6157c016802313a63fbc03e81c3026500b608f8011038600a40118025007e002430285fb08c601f4016826b0c8a3db43768271064d00a60128029023e0be2016c11f1eb900a60178023005a009432385fb003e070c08f82e50c463f0493480fb00de40dc009846700520a7405980ed023a00c401ac0cb03d23572016c0250c8e17ec01f802d1f8249a2016c025007e191c00f81c3009640dc04a8fee804b007c0e18025005600b407d853d05d60274194402d805a007c012802b201a00fa016c025005a008c04683db028a0aba016c023003e070c07d9037012e00a2012c023004a07f41ed808c804b008c00f81c3004a00b407183db00aa12d2016c025004618a413c801f0386012c77e8efb012a0c22012c02300d6047c314900d035a070c008809500363fba011c01f038600dc138827b005a008c78a832d01d2038401f812a804700bc01681c3006e09d416c8011003e00ec0708b05006a3fbc08f8023004a2b7c55380a513f900fe08f86288077070c01b82d50af600bc00f81c3006e0b5401f402d8386007c01580e1023e00bc00881c3003e2c1401b827b009e0092015d209005e0bfa012c02f003e282c5f48b1e804700bc0e18035003e2c1417980250c2618a46c6401f8682073c0e4811f038600b40158037018e055c01180b71f9201dc168880f003e2d22015c1c90386027c0e7802d0056070c0ab91af0067072416a8052805744e403f81c90386035c015805f00da0cba016c1cf0392070c019814900ba026413a921b00ee00b401d846300c202840474099815e073c0e18009017e02e47f780b680bb00cc0e7811f0386318402e8037001202fc04680c31a2e4d845a482f90b160cd2019c033013207240e1809f81ae0b5406240998066005c0e7811f038601f406f809904ea09ec7f78199061d0266019805d8392005c04c82d9023e005c2e7873b01a2354a019c1c9002e02640e181cf017e031c04f805d0146047c00b81e710da079c2cd8033019a0642051c11f06a5)) (q (ReplayFast.packedGroup 4 0x2a9a004c11100020202002c11f0002070c00b81cf0012004c0488f6d00c60014005825100920abc84183b900f5004e0e78131039201440e180130012073c0e48051002e00040e19139000e037c219800501260b54006923f00723f3c096400d82ae0fb407a84ad094a043406a8305025500260e781310392014400b800103860194006801b01be10cc002801d001202ac2568d3f0ca234da00ec1c3037a015c10a832e803700340e781310392014400081c3000e004e03b81bc801b005c0e180910292011c044800d010a099a006c017038602440e78f6d000a011c0e483b3065e0026019859e80030004014801f004a008c004807d03863d3c048817f020e03740d84001802200240148023003e009403e8013023e070c00d80df026a0b9c000802701ba026c84a830b075a03041ee8e43003a1914407800c8053008c012800900ea004c0e18029012a0c3a00fc02f003e0094009811f006200b40978d89005e007c0098031005a004401282168063007c0048011004a004c0e190370122009c01540258026008c01a8023001201d4009801f0386009481b81311df607ac303839307ae00ec0fe4025804a0232013c2e504de49a2012c02f00460f94009801f07c207ac095807306822b52004c013003e070c05d8025001201bc018803f004e) (q (ReplayFast.packedGroup 3 0x167c00580ab00b23cda005c0010006001c022800f016a036c0b0800900ce00e41ab9139039e022c08f801508320364021839b0e8e0062004c001000e003c05a8003043a011489c81cf011602a4062802101920394034814104b64ba41464007800200bc002c00f12f5000e000800f00fe02d2000c00300023a22001c0130022002c002811f0002070c0018007001210cc63280df05ca4564006882d0079001e000800700f1000e005800100060014005802b00820bf41728011023e070c93d8ee31eb20c2c934826d25463fb2005c0110015004e00080651a1d002e0178005023e0d0c1a08c6115be27f454880a505b2) (ReplayFast.packedGroup 1 0x1780010006072400240038002003c05a80450006001c08f81cf2272022c00482d5006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28582 : (runProg 6 (evenMask 217) (s28582,get4 s28582 0) p28582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u95 := (R u128 (R u96 (R u88 Z1641 88) 96) 128)
  have u94 := (R u128 (R u96 (R u88 Z1647 88) 96) 128)
  have u92 := (R u128 (R u96 (R u88 Z1650 88) 96) 128)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s28582 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4296,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z776 u77 77) u95 95),Z5063,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1930,Z5526,Z1930,Z1930⟩,⟨(R u113 Z2933 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z185,Z4655,Z185,Z185⟩,⟨(R u29 Z1044 29),Z5176,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2171,(R (R Z5682 u39 39) u103 103),Z2171,Z2171⟩,Z3325⟩,⟨⟨(R Z350 u103 103),(R Z4809 u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1341,(R Z5281 u120 120),Z1341,Z1341⟩,⟨Z2382,Z6774,Z2382,Z2382⟩,Z3675⟩,⟨⟨Z510,(R Z4933 u120 120),Z510,Z510⟩,⟨Z1723,(R (R Z5395 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z7167,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4001⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4392 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,Z5083,Z923,Z923⟩,⟨Z1960,Z5557,Z1960,Z1960⟩,⟨Z2991,(R (R Z7749 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z233 65),Z4737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1122 88),(R Z5204 u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z2212 u44 44),(R Z5770 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3399⟩,⟨⟨Z386,Z4836,Z386,Z386⟩,⟨Z1401,Z5314,Z1401,Z1401⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6811 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3741⟩,⟨⟨Z545,Z4961,Z545,Z545⟩,⟨Z1761,Z5426,Z1761,Z1761⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7398 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4484 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z970,Z5108,Z970,Z970⟩,⟨Z2045,Z5593,Z2045,Z2045⟩,⟨Z3045,(R (R Z7799 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z282,Z4761,Z282,Z282⟩,⟨(R u88 Z1175 88),Z5226,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z2302 45),Z5800,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3488⟩,⟨⟨Z460,(R Z4872 u120 120),Z460,Z460⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5336 u120 120),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3829⟩,⟨⟨Z564,Z4993,Z564,Z564⟩,⟨Z1822,(R (R Z5465 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2770,(R (R Z7453 u16 16) u80 80),Z2770,Z2770⟩,Z4155⟩⟩,⟨⟨⟨Z153,Z4595,Z153,Z153⟩,⟨(R u28 Z998 28),(R (R Z5149 u39 39) u103 103),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u45 Z2090 45),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z3183 u61 61)⟩,⟨⟨Z300,Z4787,Z300,Z300⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨(R u45 Z2334 45),(R Z5839 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3581⟩,⟨⟨Z492,Z4907,Z492,Z492⟩,⟨(R u29 Z1509 29),Z5361,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),Z7025,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3879⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5030 u39 39) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1857,(R (R Z5486 u39 39) u103 103),Z1857,Z1857⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7476 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5068,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1940,Z5542,Z1940,Z1940⟩,⟨Z2946,(R (R Z7616 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z189,(R Z4660 u120 120),Z189,Z189⟩,⟨(R u93 Z1082 93),Z5185,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2181,Z5693,Z2181,Z2181⟩,Z3335⟩,⟨⟨Z354,Z4817,Z354,Z354⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5287 u39 39) u103 103),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6783 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3710⟩,⟨⟨Z517,Z4943,Z517,Z517⟩,⟨Z1735,Z5401,Z1735,Z1735⟩,⟨(R u60 Z2645 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4403,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,Z5092,Z929,Z929⟩,⟨Z1968,(R (R (R Z5562 u39 39) u103 103) u120 120),Z1968,Z1968⟩,⟨(R Z2995 u124 124),(R (R Z7769 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z255,(R (R Z4743 u39 39) u103 103),Z255,Z255⟩,⟨(R u88 Z1133 88),Z5210,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2232,Z5777,Z2232,Z2232⟩,Z3451⟩,⟨⟨(R u88 Z395 88),Z4844,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5319 u39 39) u103 103),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6841 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3760⟩,⟨⟨Z550,Z4970,Z550,Z550⟩,⟨(R Z1788 u39 39),Z5434,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4500 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z981,Z5113,Z981,Z981⟩,⟨Z2049,Z5611,Z2049,Z2049⟩,⟨(R Z3049 u124 124),(R (R Z7818 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z287,Z4769,Z287,Z287⟩,⟨(R u88 Z1181 88),Z5230,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2313 109),(R Z5807 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩,⟨⟨Z470,(R (R Z4878 u39 39) u103 103),Z470,Z470⟩,⟨(R u29 Z1469 29),(R (R Z5344 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3858⟩,⟨⟨(R u28 Z573 28),Z4997,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1830,(R Z5469 u120 120),Z1830,Z1830⟩,⟨(R Z2781 u120 120),(R (R Z7462 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4164⟩⟩,⟨⟨⟨Z161,Z4615,Z161,Z161⟩,⟨Z1005,Z5158,Z1005,Z1005⟩,⟨(R u109 Z2121 109),(R Z5634 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z314,Z4792,Z314,Z314⟩,⟨(R u93 Z1287 93),(R Z5254 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2338 45),(R Z5853 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3596⟩,⟨⟨Z498,Z4914,Z498,Z498⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5378 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2586 49),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3883⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),Z5037,(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R Z1866 u108 108),Z5494,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2841,(R (R Z7481 u16 16) u80 80),Z2841,Z2841⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4340 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5074,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1947,Z5546,Z1947,Z1947⟩,⟨(R u60 Z2961 60),Z7624,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z193,(R Z4695 u120 120),Z193,Z193⟩,⟨Z1095,Z5195,Z1095,Z1095⟩,⟨(R Z2185 u108 108),(R (R Z5753 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3352⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4822 u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨(R u109 Z2412 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3718⟩,⟨⟨Z530,(R Z4948 u120 120),Z530,Z530⟩,⟨Z1751,Z5410,Z1751,Z1751⟩,⟨Z2651,Z7281,Z2651,Z2651⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4440 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z933,Z5096,Z933,Z933⟩,⟨Z1974,(R Z5568 u120 120),Z1974,Z1974⟩,⟨Z2999,(R (R Z7777 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z263,Z4751,Z263,Z263⟩,⟨(R Z1146 u94 94),Z5215,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2237 u108 108),(R (R Z5789 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3456⟩,⟨⟨(R u65 Z434 65),(R (R Z4860 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1415 28),(R Z5323 u120 120),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2508 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩,⟨⟨Z556,Z4974,Z556,Z556⟩,⟨(R Z1812 u103 103),Z5438,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,(R (R Z7418 u16 16) u80 80),Z2734,Z2734⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4556,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z5121,Z985,Z985⟩,⟨Z2071,Z5618,Z2071,Z2071⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7823 u44 44) u108 108),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z291,Z4774,Z291,Z291⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5237,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u109 Z2319 109),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3528⟩,⟨⟨Z476,(R Z4885 u120 120),Z476,Z476⟩,⟨(R u29 Z1477 29),Z5350,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2550 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5014,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1844 u44 44),Z5475,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2786 u120 120),(R (R Z7466 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨Z175,(R (R Z4628 u39 39) u103 103),Z175,Z175⟩,⟨(R u88 Z1021 88),Z5163,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2136,(R Z5648 u120 120),Z2136,Z2136⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z329,Z4799,Z329,Z329⟩,⟨Z1304,Z5271,Z1304,Z1304⟩,⟨(R u109 Z2358 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3639⟩,⟨⟨Z502,Z4922,Z502,Z502⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5384,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3979⟩,⟨⟨Z741,Z5045,Z741,Z741⟩,⟨(R Z1870 u108 108),(R Z5504 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7498,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z5079,Z901,Z901⟩,⟨Z1951,Z5552,Z1951,Z1951⟩,⟨Z2979,(R (R Z7741 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),Z4733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1118 u24 24),(R (R Z5200 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2189,(R (R Z5762 u39 39) u103 103),Z2189,Z2189⟩,Z3392⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4829,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1374,(R Z5299 u120 120),Z1374,Z1374⟩,⟨(R (R Z2456 u44 44) u64 64),Z6797,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3735⟩,⟨⟨Z541,Z4957,Z541,Z541⟩,⟨Z1756,Z5422,Z1756,Z1756⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7301 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R Z4033 u120 120)⟩⟩,⟨⟨⟨Z87,(R Z4453 u120 120),Z87,Z87⟩,⟨Z959,Z5103,Z959,Z959⟩,⟨Z2041,(R Z5577 u120 120),Z2041,Z2041⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7785,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z270,Z4755,Z270,Z270⟩,⟨(R Z1170 u24 24),Z5220,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2241,(R (R Z5794 u39 39) u103 103),Z2241,Z2241⟩,Z3463⟩,⟨⟨(R u65 Z447 65),Z4866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5331,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u113 Z2513 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3793⟩,⟨⟨Z560,(R (R Z4983 u39 39) u103 103),Z560,Z560⟩,⟨(R Z1817 u103 103),Z5448,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,(R (R Z7445 u16 16) u80 80),Z2750,Z2750⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4573 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z991 28),(R (R Z5130 u39 39) u103 103),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5623,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7834,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z295,(R Z4780 u120 120),Z295,Z295⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5241,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u45 Z2330 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3538⟩,⟨⟨Z486,Z4896,Z486,Z486⟩,⟨(R u29 Z1505 29),Z5356,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),Z7012,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩,⟨⟨Z671,Z5023,Z671,Z671⟩,⟨Z1850,(R (R Z5481 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u63 Z2796 63),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4200⟩⟩,⟨⟨⟨Z181,(R (R (R Z4636 u39 39) u103 103) u120 120),Z181,Z181⟩,⟨Z1031,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1031,Z1031⟩,⟨(R Z2159 u44 44),Z5674,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3319⟩,⟨⟨Z343,Z4804,Z343,Z343⟩,⟨(R u28 Z1321 28),(R (R Z5277 u39 39) u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2362 109),Z6742,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3656⟩,⟨⟨Z506,Z4928,Z506,Z506⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5390 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),Z7148,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3989⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z5058,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨(R u109 Z1917 109),Z5515,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2908 49),Z7553,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5064,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1934,Z5527,Z1934,Z1934⟩,⟨(R u113 Z2934 113),Z7606,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z186,Z4656,Z186,Z186⟩,⟨(R u93 Z1070 93),Z5178,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2172,(R (R (R Z5683 u39 39) u103 103) u120 120),Z2172,Z2172⟩,Z3331⟩,⟨⟨(R Z351 u103 103),Z4811,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1342,Z5283,Z1342,Z1342⟩,⟨(R u45 Z2383 45),Z6776,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3677⟩,⟨⟨Z511,Z4935,Z511,Z511⟩,⟨Z1727,Z5397,Z1727,Z1727⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4011⟩⟩,⟨⟨⟨Z61,Z4395,Z61,Z61⟩,⟨Z924,(R Z5084 u120 120),Z924,Z924⟩,⟨Z1963,(R (R Z5559 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2992,(R (R Z7750 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),Z4738,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1124 88),Z5206,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2229,Z5772,Z2229,Z2229⟩,Z3417⟩,⟨⟨(R u88 Z389 88),Z4840,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1402,Z5315,Z1402,Z1402⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6813,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3756⟩,⟨⟨Z546,(R Z4962 u120 120),Z546,Z546⟩,⟨Z1762,(R Z5427 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2682 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4051⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4487,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z971,Z5109,Z971,Z971⟩,⟨Z2046,Z5608,Z2046,Z2046⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7800 u44 44) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z283,(R Z4764 u120 120),Z283,Z283⟩,⟨(R u88 Z1177 88),(R (R Z5227 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z2303 45),Z5802,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3489⟩,⟨⟨Z465,Z4874,Z465,Z465⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5338,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u113 Z2521 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3830⟩,⟨⟨Z565,(R (R Z4994 u39 39) u103 103),Z565,Z565⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨Z2777,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2777,Z2777⟩,Z4156⟩⟩,⟨⟨⟨Z158,Z4596,Z158,Z158⟩,⟨Z999,Z5150,Z999,Z999⟩,⟨(R u109 Z2110 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z302,Z4789,Z302,Z302⟩,⟨(R u29 Z1255 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2335 45),(R Z5843 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3589⟩,⟨⟨Z495,Z4909,Z495,Z495⟩,⟨(R u29 Z1510 29),Z5373,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2574,Z7060,Z2574,Z2574⟩,Z3880⟩,⟨⟨(R Z696 u13 13),(R (R Z5031 u39 39) u103 103),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1860,Z5489,Z1860,Z1860⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7477 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5069 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,(R (R Z5543 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u60 Z2950 60),Z7618,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z190,Z4667,Z190,Z190⟩,⟨(R u93 Z1083 93),(R Z5188 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2182,(R Z5694 u120 120),Z2182,Z2182⟩,Z3337⟩,⟨⟨Z357,(R (R Z4818 u39 39) u103 103),Z357,Z357⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z5288 u39 39) u103 103) u120 120),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2395 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3712⟩,⟨⟨Z518,(R (R Z4944 u39 39) u103 103),Z518,Z518⟩,⟨Z1736,Z5403,Z1736,Z1736⟩,⟨(R u60 Z2646 60),(R (R Z7258 u44 44) u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩,(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4404,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z930,Z5093,Z930,Z930⟩,⟨Z1971,(R (R Z5564 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2996 u124 124),Z7771,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z259,Z4744,Z259,Z259⟩,⟨(R u88 Z1134 88),Z5212,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2234,(R Z5779 u120 120),Z2234,Z2234⟩,Z3452⟩,⟨⟨(R u88 Z398 88),(R Z4845 u120 120),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5320,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u49 Z2505 49),Z6845,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3761⟩,⟨⟨Z551,(R (R Z4971 u39 39) u103 103),Z551,Z551⟩,⟨Z1789,(R (R Z5435 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4507,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z5117,Z982,Z982⟩,⟨Z2050,(R Z5613 u120 120),Z2050,Z2050⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7819 u44 44) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z288,Z4770,Z288,Z288⟩,⟨(R u88 Z1184 88),(R Z5231 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2314 109),Z5809,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3505⟩,⟨⟨Z471,(R (R (R Z4879 u39 39) u103 103) u120 120),Z471,Z471⟩,⟨(R u29 Z1470 29),Z5345,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2531 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3859⟩,⟨⟨(R u28 Z579 28),(R Z4998 u120 120),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1831,Z5471,Z1831,Z1831⟩,⟨(R Z2782 u120 120),(R (R Z7463 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4167⟩⟩,⟨⟨⟨Z162,(R (R Z4623 u39 39) u103 103),Z162,Z162⟩,⟨(R u28 Z1009 28),Z5159,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z2122 109),Z5638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z317,Z4794,Z317,Z317⟩,⟨(R u93 Z1292 93),Z5268,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2339 45),(R Z5858 u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3613⟩,⟨⟨Z499,Z4916,Z499,Z499⟩,⟨(R u29 Z1567 29),Z5380,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3884⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z5038 u120 120),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1867,(R Z5495 u120 120),Z1867,Z1867⟩,⟨Z2843,(R (R Z7484 u16 16) u80 80),Z2843,Z2843⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5075,Z883,Z883⟩,⟨Z1948,(R Z5547 u120 120),Z1948,Z1948⟩,⟨(R u60 Z2962 60),Z7628,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z194,Z4703,Z194,Z194⟩,⟨Z1102,Z5196,Z1102,Z1102⟩,⟨(R Z2186 u108 108),Z5754,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3361⟩,⟨⟨(R Z376 u24 24),Z4824,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u28 Z1362 28),(R Z5294 u120 120),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2421 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3719⟩,⟨⟨Z531,Z4952,Z531,Z531⟩,⟨Z1752,(R Z5413 u120 120),Z1752,Z1752⟩,⟨Z2664,(R (R Z7294 u16 16) u80 80),Z2664,Z2664⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z5097,Z934,Z934⟩,⟨Z1975,Z5570,Z1975,Z1975⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7778 u44 44) u108 108),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z264,Z4752,Z264,Z264⟩,⟨Z1148,Z5216,Z1148,Z1148⟩,⟨(R Z2238 u108 108),(R (R Z5790 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3458⟩,⟨⟨(R u65 Z440 65),Z4861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1416 28),Z5325,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u113 Z2509 113),Z6858,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3767⟩,⟨⟨Z557,(R Z4975 u120 120),Z557,Z557⟩,⟨(R Z1813 u103 103),(R Z5439 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2747,(R (R Z7419 u16 16) u80 80),Z2747,Z2747⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4559 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z986,Z5122,Z986,Z986⟩,⟨Z2074,Z5619,Z2074,Z2074⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7824 u44 44) u108 108),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z292,Z4775,Z292,Z292⟩,⟨(R u88 Z1230 88),Z5238,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 Z2322 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3531⟩,⟨⟨Z478,Z4887,Z478,Z478⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5353,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2551 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5017 u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨Z2787,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z2787,Z2787⟩,Z4183⟩⟩,⟨⟨⟨Z176,(R (R Z4631 u39 39) u103 103),Z176,Z176⟩,⟨(R u88 Z1022 88),(R (R Z5165 u39 39) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2156,(R (R Z5664 u39 39) u103 103),Z2156,Z2156⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z331,Z4800,Z331,Z331⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨(R u109 Z2359 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩,⟨⟨Z503,Z4923,Z503,Z503⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5385,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3980⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5047 u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1871,Z5511,Z1871,Z1871⟩,⟨(R (R Z2864 u24 24) u64 64),Z7522,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4373,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z5080 u39 39) u103 103),Z907,Z907⟩,⟨Z1954,Z5553,Z1954,Z1954⟩,⟨Z2982,Z7743,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z226 65),Z4734,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),Z5201,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2209,(R (R Z5763 u39 39) u103 103),Z2209,Z2209⟩,Z3393⟩,⟨⟨Z380,(R (R Z4830 u39 39) u103 103),Z380,Z380⟩,⟨Z1375,(R Z5303 u120 120),Z1375,Z1375⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6799 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3737⟩,⟨⟨Z542,(R (R Z4958 u39 39) u103 103),Z542,Z542⟩,⟨Z1757,(R (R Z5423 u39 39) u103 103),Z1757,Z1757⟩,⟨(R Z2677 u120 120),(R (R Z7303 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z4035 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4456 u120 120),Z88,Z88⟩,⟨Z960,Z5105,Z960,Z960⟩,⟨Z2042,Z5579,Z2042,Z2042⟩,⟨(R u60 Z3009 60),Z7788,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z275,Z4756,Z275,Z275⟩,⟨(R Z1171 u24 24),Z5222,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2297 45),Z5796,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3464⟩,⟨⟨(R u65 Z452 65),(R (R Z4868 u39 39) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R (R Z5332 u39 39) u103 103),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u113 Z2515 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩,⟨⟨Z561,Z4985,Z561,Z561⟩,⟨Z1818,(R Z5450 u120 120),Z1818,Z1818⟩,⟨Z2754,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z2754,Z2754⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4576 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,Z5131,Z992,Z992⟩,⟨(R Z2082 u120 120),(R (R Z5625 u39 39) u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7838,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z296,Z4782,Z296,Z296⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5242,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u45 Z2331 45),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3540⟩,⟨⟨Z488,(R Z4899 u120 120),Z488,Z488⟩,⟨(R u29 Z1506 29),Z5357,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),Z7013,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5025 u120 120),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1851,(R (R Z5482 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u63 Z2802 63),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4203⟩⟩,⟨⟨⟨Z182,(R (R Z4643 u39 39) u103 103),Z182,Z182⟩,⟨(R u88 Z1034 88),(R (R Z5170 u39 39) u103 103),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2160 u44 44),(R Z5676 u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3320⟩,⟨⟨Z347,(R (R Z4805 u39 39) u103 103),Z347,Z347⟩,⟨(R u28 Z1322 28),Z5278,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2363 109),Z6761,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3671⟩,⟨⟨Z507,(R (R Z4929 u39 39) u103 103),Z507,Z507⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5391 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3992⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5059,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1920 u103 103),Z5516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),Z7554,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4308,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5065 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,(R Z5528 u120 120),Z1936,Z1936⟩,⟨(R u113 Z2939 113),Z7607,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z187,(R Z4657 u120 120),Z187,Z187⟩,⟨(R u93 Z1076 93),(R Z5179 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,(R (R Z5685 u39 39) u103 103),Z2179,Z2179⟩,Z3333⟩,⟨⟨(R Z352 u103 103),Z4814,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,(R (R Z5285 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6779 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3707⟩,⟨⟨Z512,Z4937,Z512,Z512⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨Z2626,(R (R Z7197 u16 16) u80 80),Z2626,Z2626⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4401,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z5088,Z926,Z926⟩,⟨Z1966,(R (R Z5560 u39 39) u103 103),Z1966,Z1966⟩,⟨(R Z2993 u124 124),(R (R Z7752 u44 44) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4739,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u88 Z1125 88),Z5208,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2230,Z5774,Z2230,Z2230⟩,Z3424⟩,⟨⟨(R u88 Z391 88),(R (R Z4841 u39 39) u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1406,Z5317,Z1406,Z1406⟩,⟨(R u128 Z2469 128),Z6815,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3758⟩,⟨⟨Z547,Z4966,Z547,Z547⟩,⟨Z1763,Z5429,Z1763,Z1763⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4492,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z5110,Z979,Z979⟩,⟨Z2047,(R (R Z5609 u39 39) u103 103),Z2047,Z2047⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7801 u44 44) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z284,Z4766,Z284,Z284⟩,⟨(R u88 Z1178 88),Z5228,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z2306 45),(R Z5803 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3495⟩,⟨⟨Z466,(R (R Z4876 u39 39) u103 103),Z466,Z466⟩,⟨(R (R u28 Z1434 28) u32 32),Z5342,(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨Z2522,Z6909,Z2522,Z2522⟩,Z3832⟩,⟨⟨Z567,Z4995,Z567,Z567⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨Z2778,(R (R Z7455 u16 16) u80 80),Z2778,Z2778⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨Z159,Z4603,Z159,Z159⟩,⟨(R u28 Z1003 28),(R Z5153 u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z2115 109),Z5632,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 Z3196 128)⟩,⟨⟨Z305,Z4790,Z305,Z305⟩,⟨(R u93 Z1281 93),Z5252,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2336 45),Z5845,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3591⟩,⟨⟨Z496,Z4912,Z496,Z496⟩,⟨(R u29 Z1564 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3881⟩,⟨⟨Z715,(R (R (R Z5032 u39 39) u103 103) u120 120),Z715,Z715⟩,⟨Z1863,(R Z5490 u120 120),Z1863,Z1863⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7479 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4337 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5071,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1945,Z5544,Z1945,Z1945⟩,⟨(R u60 Z2958 60),Z7619,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z191,(R Z4677 u120 120),Z191,Z191⟩,⟨(R u93 Z1088 93),Z5193,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2183 u108 108),(R Z5698 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3339⟩,⟨⟨Z360,Z4819,Z360,Z360⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5290 u39 39) u103 103),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3715⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨Z1737,(R Z5404 u120 120),Z1737,Z1737⟩,⟨Z2647,(R (R Z7275 u44 44) u108 108),Z2647,Z2647⟩,(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z931,(R (R Z5094 u39 39) u103 103),Z931,Z931⟩,⟨Z1972,Z5566,Z1972,Z1972⟩,⟨Z2997,Z7773,Z2997,Z2997⟩⟩,⟨⟨Z261,Z4746,Z261,Z261⟩,⟨(R u88 Z1137 88),Z5213,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,Z3454⟩,⟨⟨(R Z401 u80 80),Z4847,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5321,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u113 Z2506 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩,⟨⟨Z554,Z4972,Z554,Z554⟩,⟨Z1799,Z5436,Z1799,Z1799⟩,⟨(R u113 Z2726 113),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z983,Z5118,Z983,Z983⟩,⟨Z2067,Z5615,Z2067,Z2067⟩,⟨(R Z3051 u127 127),(R (R Z7820 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z289,Z4771,Z289,Z289⟩,⟨Z1186,Z5233,Z1186,Z1186⟩,⟨(R u109 Z2315 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩,⟨⟨Z472,(R (R Z4881 u39 39) u103 103),Z472,Z472⟩,⟨(R u29 Z1473 29),Z5346,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2532 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3860⟩,⟨⟨Z593,Z5000,Z593,Z593⟩,⟨Z1834,(R (R Z5473 u39 39) u103 103),Z1834,Z1834⟩,⟨(R Z2783 u120 120),(R (R Z7464 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4168⟩⟩,⟨⟨⟨Z165,(R (R Z4624 u39 39) u103 103),Z165,Z165⟩,⟨(R u88 Z1016 88),Z5160,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 Z2128 109),(R Z5639 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z323 u39 39),(R Z4795 u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2356 109),(R Z5864 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨Z500,(R Z4917 u120 120),Z500,Z500⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5382 u39 39) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3885⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z5042,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R Z1868 u108 108),(R Z5499 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2846,(R (R Z7494 u44 44) u108 108),Z2846,Z2846⟩,(R Z4239 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4356 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z5076,Z894,Z894⟩,⟨Z1949,Z5549,Z1949,Z1949⟩,⟨Z2965,(R (R Z7734 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),(R Z4715 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),Z5198,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2187,(R Z5757 u120 120),Z2187,Z2187⟩,Z3372⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4826,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 Z1368 28),Z5296,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6789 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3722⟩,⟨⟨Z536,Z4953,Z536,Z536⟩,⟨Z1753,Z5419,Z1753,Z1753⟩,⟨Z2670,(R (R Z7298 u16 16) u80 80),Z2670,Z2670⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R Z5098 u120 120),Z936,Z936⟩,⟨Z1976,Z5572,Z1976,Z1976⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7779 u44 44) u108 108),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z265,Z4753,Z265,Z265⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨(R Z2239 u108 108),(R (R Z5791 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3460⟩,⟨⟨(R u65 Z441 65),Z4863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5328,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u113 Z2511 113),Z6860,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3773⟩,⟨⟨Z558,Z4977,Z558,Z558⟩,⟨(R Z1814 u103 103),Z5441,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2748,(R (R Z7421 u16 16) u80 80),Z2748,Z2748⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4560 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,(R Z5123 u120 120),Z988,Z988⟩,⟨(R (R Z2079 u103 103) u120 120),Z5620,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7828 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4776 u39 39) u103 103),Z293,Z293⟩,⟨(R u96 (R u88 Z1232 88) 96),(R (R Z5239 u39 39) u103 103),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z5823 u39 39) u103 103),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3533⟩,⟨⟨Z479,(R Z4890 u120 120),Z479,Z479⟩,⟨(R u93 Z1493 93),Z5354,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2552 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3873⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5019,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1847,(R Z5477 u120 120),Z1847,Z1847⟩,⟨(R u63 Z2789 63),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z4184⟩⟩,⟨⟨⟨Z177,(R (R Z4632 u39 39) u103 103),Z177,Z177⟩,⟨(R u88 Z1027 88),(R (R Z5166 u39 39) u103 103),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2157 u44 44),Z5666,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z334,Z4801,Z334,Z334⟩,⟨(R u28 Z1309 28),(R Z5273 u120 120),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2360 109),Z6734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3649⟩,⟨⟨Z504,Z4924,Z504,Z504⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5386 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3983⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5052 u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u109 Z1905 109),Z5512,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7546 u44 44) u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4381,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5081,Z908,Z908⟩,⟨Z1956,Z5554,Z1956,Z1956⟩,⟨Z2989,Z7745,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z227 65),Z4735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1120,Z5202,Z1120,Z1120⟩,⟨(R Z2210 u44 44),(R (R (R Z5764 u39 39) u103 103) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3395⟩,⟨⟨(R u88 Z382 88),Z4831,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6801,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3738⟩,⟨⟨Z543,Z4959,Z543,Z543⟩,⟨Z1759,Z5424,Z1759,Z1759⟩,⟨(R Z2678 u124 124),(R (R Z7370 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z4036 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4481 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,Z5106,Z962,Z962⟩,⟨Z2043,(R Z5582 u120 120),Z2043,Z2043⟩,⟨(R u63 Z3018 63),(R (R Z7797 u44 44) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z277,Z4758,Z277,Z277⟩,⟨(R Z1172 u24 24),Z5223,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2298 45),Z5797,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3465⟩,⟨⟨(R Z455 u77 77),Z4869,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u28 Z1427 28),Z5334,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u113 Z2516 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3826⟩,⟨⟨Z562,Z4986,Z562,Z562⟩,⟨Z1819,Z5452,Z1819,Z1819⟩,⟨Z2768,(R (R Z7447 u16 16) u80 80),Z2768,Z2768⟩,Z4132⟩⟩,⟨⟨⟨Z141,(R (R Z4591 u39 39) u103 103),Z141,Z141⟩,⟨Z993,Z5132,Z993,Z993⟩,⟨(R u45 Z2084 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z297,Z4784,Z297,Z297⟩,⟨(R u96 (R u88 Z1244 88) 96),(R Z5243 u120 120),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u45 Z2332 45),(R (R Z5830 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3542⟩,⟨⟨Z489,Z4904,Z489,Z489⟩,⟨(R u29 Z1507 29),Z5358,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3877⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5027,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1854,(R (R Z5483 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u63 Z2805 63),(R (R Z7474 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4207⟩⟩,⟨⟨⟨Z183,(R (R Z4644 u39 39) u103 103),Z183,Z183⟩,⟨(R Z1039 u92 92),Z5173,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2162 u44 44),(R (R Z5680 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3321⟩,⟨⟨(R Z348 u103 103),Z4806,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u28 Z1323 28),Z5279,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2364 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3672⟩,⟨⟨Z508,Z4931,Z508,Z508⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5392 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3996⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z5060,(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1924,(R (R Z5524 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z7555,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5066,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R Z2942 u125 125),(R (R Z7612 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z188,(R Z4659 u120 120),Z188,Z188⟩,⟨(R u93 Z1077 93),(R Z5183 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2180,Z5688,Z2180,Z2180⟩,Z3334⟩,⟨⟨Z353,Z4816,Z353,Z353⟩,⟨Z1353,(R (R Z5286 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2386 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3708⟩,⟨⟨Z513,Z4938,Z513,Z513⟩,⟨Z1730,(R Z5399 u120 120),Z1730,Z1730⟩,⟨Z2628,(R (R Z7198 u16 16) u80 80),Z2628,Z2628⟩,Z4015⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4402,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨Z1967,(R (R Z5561 u39 39) u103 103),Z1967,Z1967⟩,⟨(R Z2994 u124 124),Z7757,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z247,Z4742,Z247,Z247⟩,⟨Z1131,Z5209,Z1131,Z1131⟩,⟨Z2231,(R Z5775 u120 120),Z2231,Z2231⟩,Z3427⟩,⟨⟨Z392,Z4842,Z392,Z392⟩,⟨(R (R Z1407 u92 92) u95 95),Z5318,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u128 Z2475 128),Z6840,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3759⟩,⟨⟨Z548,Z4967,Z548,Z548⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4065⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z5111 u120 120),Z980,Z980⟩,⟨Z2048,Z5610,Z2048,Z2048⟩,⟨(R (R Z3048 u124 124) u127 127),Z7803,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z286,Z4768,Z286,Z286⟩,⟨(R u88 Z1180 88),Z5229,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5805,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3498⟩,⟨⟨Z469,(R (R Z4877 u39 39) u103 103),Z469,Z469⟩,⟨(R u29 Z1468 29),Z5343,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2525 49),Z6911,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3854⟩,⟨⟨(R u28 Z568 28),Z4996,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1828,Z5468,Z1828,Z1828⟩,⟨Z2780,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2780,Z2780⟩,(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨Z160,(R Z4608 u120 120),Z160,Z160⟩,⟨(R u28 Z1004 28),(R (R Z5157 u39 39) u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z2116 109),Z5633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z308,(R (R Z4791 u39 39) u103 103),Z308,Z308⟩,⟨(R u93 Z1286 93),Z5253,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2337 45),(R Z5848 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3595⟩,⟨⟨Z497,(R (R Z4913 u39 39) u103 103),Z497,Z497⟩,⟨(R u29 Z1565 29),Z5377,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3882⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R (R Z5034 u39 39) u103 103),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R Z1865 u108 108),Z5492,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7480 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4339 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5073,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1946,Z5545,Z1946,Z1946⟩,⟨(R u60 Z2959 60),Z7620,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z192,Z4687,Z192,Z192⟩,⟨Z1091,Z5194,Z1091,Z1091⟩,⟨(R Z2184 u108 108),(R Z5703 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3341⟩,⟨⟨Z366,Z4821,Z366,Z366⟩,⟨(R (R Z1359 u92 92) u94 94),Z5292,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2409 109),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3716⟩,⟨⟨Z522,Z4947,Z522,Z522⟩,⟨Z1749,(R Z5408 u120 120),Z1749,Z1749⟩,⟨(R u60 Z2648 60),Z7280,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z5095,Z932,Z932⟩,⟨Z1973,Z5567,Z1973,Z1973⟩,⟨(R Z2998 u124 124),(R (R Z7776 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z262,(R Z4747 u120 120),Z262,Z262⟩,⟨Z1140,(R (R Z5214 u39 39) u103 103),Z1140,Z1140⟩,⟨(R Z2236 u108 108),(R Z5784 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3455⟩,⟨⟨(R u1 Z408 1),Z4859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1412 u95 95),Z5322,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩,⟨⟨Z555,Z4973,Z555,Z555⟩,⟨Z1800,Z5437,Z1800,Z1800⟩,⟨(R Z2731 u125 125),(R (R Z7417 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4555,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,(R (R Z5119 u39 39) u103 103),Z984,Z984⟩,⟨Z2069,(R (R Z5617 u39 39) u103 103),Z2069,Z2069⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7821 u44 44) u108 108),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z290,Z4772,Z290,Z290⟩,⟨(R Z1200 u95 95),Z5235,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 Z2318 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3527⟩,⟨⟨Z475,Z4884,Z475,Z475⟩,⟨(R u29 Z1474 29),(R Z5348 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5013 u39 39) u103 103),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1837,Z5474,Z1837,Z1837⟩,⟨(R Z2784 u120 120),(R (R Z7465 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨Z172,(R (R Z4627 u39 39) u103 103),Z172,Z172⟩,⟨Z1018,(R Z5161 u120 120),Z1018,Z1018⟩,⟨Z2133,Z5645,Z2133,Z2133⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z328,Z4797,Z328,Z328⟩,⟨(R u93 Z1299 93),Z5270,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2357 109),Z6714,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩,⟨⟨Z501,Z4921,Z501,Z501⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5383,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2590 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3886⟩,⟨⟨Z724,(R Z5043 u120 120),Z724,Z724⟩,⟨(R Z1869 u108 108),Z5501,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2852,Z7496,Z2852,Z2852⟩,(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z900,Z5078,Z900,Z900⟩,⟨Z1950,(R (R Z5551 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2978,Z7738,Z2978,Z2978⟩⟩,⟨⟨(R Z218 u13 13),(R Z4716 u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R Z1117 u24 24),Z5199,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2188 u108 108),Z5759,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3385⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4828,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1369 28),Z5298,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2435,(R (R Z6791 u16 16) u80 80),Z2435,Z2435⟩,Z3733⟩,⟨⟨Z539,Z4954,Z539,Z539⟩,⟨Z1755,Z5421,Z1755,Z1755⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,Z5100,Z941,Z941⟩,⟨Z2030,(R Z5573 u120 120),Z2030,Z2030⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7780 u44 44) u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z267,Z4754,Z267,Z267⟩,⟨(R Z1169 u24 24),(R Z5218 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2240 u108 108),(R (R (R Z5792 u39 39) u103 103) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R Z4864 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1421 28),Z5330,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u113 Z2512 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3774⟩,⟨⟨Z559,Z4982,Z559,Z559⟩,⟨Z1815,(R (R Z5446 u39 39) u103 103),Z1815,Z1815⟩,⟨Z2749,(R (R Z7444 u16 16) u80 80),Z2749,Z2749⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4565,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z5129,Z989,Z989⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5621 u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3158,(R (R Z7830 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z294,Z4777,Z294,Z294⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5240,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z2329,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2329,Z2329⟩,Z3536⟩,⟨⟨Z483,(R Z4894 u120 120),Z483,Z483⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R Z5355 u39 39) u103 103),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,⟨(R u113 Z2553 113),Z7011,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3874⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5021 u39 39) u103 103),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨(R u63 Z2792 63),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z4191⟩⟩,⟨⟨⟨Z178,(R (R (R Z4635 u39 39) u103 103) u120 120),Z178,Z178⟩,⟨(R u88 Z1028 88),(R (R Z5167 u39 39) u103 103),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2158 u44 44),(R (R Z5672 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3317⟩,⟨⟨Z340,Z4803,Z340,Z340⟩,⟨(R u28 Z1311 28),Z5275,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2361 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3651⟩,⟨⟨Z505,Z4927,Z505,Z505⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5388,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3984⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5057,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u109 Z1906 109),(R (R Z5513 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7552,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4391 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,Z5082,Z920,Z920⟩,⟨Z1957,(R Z5555 u120 120),Z1957,Z1957⟩,⟨Z2990,(R (R Z7748 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z232 65),Z4736,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),Z5203,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z5766 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3397⟩,⟨⟨(R u88 Z385 88),(R Z4834 u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R Z5308 u120 120),Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),Z6810,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3739⟩,⟨⟨Z544,Z4960,Z544,Z544⟩,⟨Z1760,Z5425,Z1760,Z1760⟩,⟨(R (R Z2679 u120 120) u124 124),Z7371,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z4043⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4483 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z967,(R (R Z5107 u39 39) u103 103),Z967,Z967⟩,⟨Z2044,(R (R Z5590 u39 39) u103 103),Z2044,Z2044⟩,⟨Z3041,(R (R Z7798 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z281,(R (R Z4760 u39 39) u103 103),Z281,Z281⟩,⟨(R Z1173 u24 24),Z5225,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2299 45),(R Z5798 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩,⟨⟨Z459,Z4871,Z459,Z459⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5335,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u113 Z2518 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3827⟩,⟨⟨Z563,(R Z4987 u120 120),Z563,Z563⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨Z2769,(R (R Z7448 u16 16) u80 80),Z2769,Z2769⟩,Z4136⟩⟩,⟨⟨⟨Z146,(R (R Z4592 u39 39) u103 103),Z146,Z146⟩,⟨(R u28 Z997 28),Z5148,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u45 Z2089 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z299,Z4785,Z299,Z299⟩,⟨(R (R u88 Z1250 88) u120 120),Z5245,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R u45 Z2333 45),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3564⟩,⟨⟨Z491,Z4906,Z491,Z491⟩,⟨(R u29 Z1508 29),(R Z5359 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),Z7023,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3878⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5029 u39 39) u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1856,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1856,Z1856⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7475 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4215⟩⟩,⟨⟨⟨Z184,Z4651,Z184,Z184⟩,⟨Z1042,(R Z5174 u120 120),Z1042,Z1042⟩,⟨Z2170,(R (R Z5681 u39 39) u103 103),Z2170,Z2170⟩,Z3323⟩,⟨⟨(R Z349 u103 103),Z4808,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1332,Z5280,Z1332,Z1332⟩,⟨(R u109 Z2365 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3674⟩,⟨⟨Z509,Z4932,Z509,Z509⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5393 u39 39) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4000⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z5061,(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1925,Z5525,Z1925,Z1925⟩,⟨(R u113 Z2928 113),Z7588,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28582 ok28582)
